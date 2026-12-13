// The functions of `src/internal/vg_p384_comb_madd.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb_madd:
	mov v29.d[0], x30
	umov x30, v29.d[1]
	add x27, x0, #480
	movz x7, #0, lsl #0
	cmeq v18.2d, v19.2d, v24.2d
	ldp x8, x9, [x0, #96]
	ldp x10, x16, [x0, #112]
	ldp x24, x25, [x0, #128]
	add v19.2d, v19.2d, v20.2d
	ldr x1, [x27, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	ldp q17, q16, [x30, #0]
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x2, x1, x9
	bit v1.16b, v16.16b, v18.16b
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	ldp q17, q16, [x30, #32]
	adcs x12, x12, x2
	umulh x2, x1, x24
	adcs x13, x13, x2
	bit v2.16b, v17.16b, v18.16b
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x27, #8]
	mul x2, x1, x8
	bit v3.16b, v16.16b, v18.16b
	adds x22, x22, x2
	mul x2, x1, x9
	adcs x23, x23, x2
	ldp q17, q16, [x30, #64]
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	bit v5.16b, v16.16b, v18.16b
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x1, x8
	cmeq v18.2d, v19.2d, v24.2d
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	add v19.2d, v19.2d, v20.2d
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	ldp q17, q16, [x30, #96]
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	bit v0.16b, v17.16b, v18.16b
	ldr x1, [x27, #16]
	mul x2, x1, x8
	adds x23, x23, x2
	bit v1.16b, v16.16b, v18.16b
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	ldp q17, q16, [x30, #128]
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x24
	bit v2.16b, v17.16b, v18.16b
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x1, x8
	adds x11, x11, x2
	umulh x2, x1, x9
	ldp q17, q16, [x30, #160]
	adcs x12, x12, x2
	umulh x2, x1, x10
	adcs x13, x13, x2
	bit v4.16b, v17.16b, v18.16b
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x1, x25
	adc x21, x21, x2
	ldr x1, [x27, #24]
	cmeq v18.2d, v19.2d, v24.2d
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	add v19.2d, v19.2d, v20.2d
	mul x2, x1, x10
	adcs x13, x13, x2
	mul x2, x1, x16
	ldp q17, q16, [x30, #192]
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	bit v0.16b, v17.16b, v18.16b
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x1, x8
	bit v1.16b, v16.16b, v18.16b
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	ldp q17, q16, [x30, #224]
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	bit v2.16b, v17.16b, v18.16b
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	bit v3.16b, v16.16b, v18.16b
	adc x4, x4, x2
	ldr x1, [x27, #32]
	mul x2, x1, x8
	adds x12, x12, x2
	ldp q17, q16, [x30, #256]
	mul x2, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	bit v4.16b, v17.16b, v18.16b
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	bit v5.16b, v16.16b, v18.16b
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	cmeq v18.2d, v19.2d, v24.2d
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	add v19.2d, v19.2d, v20.2d
	adcs x14, x14, x2
	umulh x2, x1, x10
	adcs x15, x15, x2
	ldp q17, q16, [x30, #288]
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x25
	adc x5, x5, x2
	ldr x1, [x27, #40]
	bit v1.16b, v16.16b, v18.16b
	mul x2, x1, x8
	adds x13, x13, x2
	mul x2, x1, x9
	ldp q17, q16, [x30, #320]
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	bit v2.16b, v17.16b, v18.16b
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	bit v3.16b, v16.16b, v18.16b
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	ldp q17, q16, [x30, #352]
	adds x14, x14, x2
	umulh x2, x1, x9
	adcs x15, x15, x2
	bit v4.16b, v17.16b, v18.16b
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x1, x24
	adcs x5, x5, x2
	umulh x2, x1, x25
	cmeq v18.2d, v19.2d, v24.2d
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	add v19.2d, v19.2d, v20.2d
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	ldp q17, q16, [x30, #384]
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	bit v0.16b, v17.16b, v18.16b
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	bit v1.16b, v16.16b, v18.16b
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	ldp q17, q16, [x30, #416]
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	bit v2.16b, v17.16b, v18.16b
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	bit v3.16b, v16.16b, v18.16b
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	ldp q17, q16, [x30, #448]
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	bit v4.16b, v17.16b, v18.16b
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	bit v5.16b, v16.16b, v18.16b
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	cmeq v18.2d, v19.2d, v24.2d
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	add v19.2d, v19.2d, v20.2d
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	ldp q17, q16, [x30, #480]
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	bit v0.16b, v17.16b, v18.16b
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	bit v1.16b, v16.16b, v18.16b
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	ldp q17, q16, [x30, #512]
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	bit v2.16b, v17.16b, v18.16b
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	bit v3.16b, v16.16b, v18.16b
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	ldp q17, q16, [x30, #544]
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	bit v4.16b, v17.16b, v18.16b
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	bit v5.16b, v16.16b, v18.16b
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	cmeq v18.2d, v19.2d, v24.2d
	stp x17, x22, [x27, #96]
	stp x23, x11, [x27, #112]
	stp x12, x13, [x27, #128]
	add v19.2d, v19.2d, v20.2d
	movz x7, #0, lsl #0
	ldp x8, x9, [x0, #144]
	ldp x10, x16, [x0, #160]
	ldp x24, x25, [x0, #176]
	ldp q17, q16, [x30, #576]
	ldr x1, [x27, #48]
	mul x17, x1, x8
	mul x22, x1, x9
	bit v0.16b, v17.16b, v18.16b
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	bit v1.16b, v16.16b, v18.16b
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x2, x1, x9
	ldp q17, q16, [x30, #608]
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	bit v2.16b, v17.16b, v18.16b
	adcs x12, x12, x2
	umulh x2, x1, x24
	adcs x13, x13, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x27, #56]
	ldp q17, q16, [x30, #640]
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	adcs x23, x23, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	bit v5.16b, v16.16b, v18.16b
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	cmeq v18.2d, v19.2d, v24.2d
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x1, x8
	add v19.2d, v19.2d, v20.2d
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	ldp q17, q16, [x30, #672]
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	bit v1.16b, v16.16b, v18.16b
	ldr x1, [x27, #64]
	mul x2, x1, x8
	adds x23, x23, x2
	ldp q17, q16, [x30, #704]
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	bit v2.16b, v17.16b, v18.16b
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x24
	bit v3.16b, v16.16b, v18.16b
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	ldp q17, q16, [x30, #736]
	adc x21, x7, x7
	umulh x2, x1, x8
	adds x11, x11, x2
	umulh x2, x1, x9
	bit v4.16b, v17.16b, v18.16b
	adcs x12, x12, x2
	umulh x2, x1, x10
	adcs x13, x13, x2
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	cmeq v18.2d, v19.2d, v24.2d
	umulh x2, x1, x25
	adc x21, x21, x2
	ldr x1, [x27, #72]
	add v19.2d, v19.2d, v20.2d
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	ldp q17, q16, [x30, #768]
	mul x2, x1, x10
	adcs x13, x13, x2
	mul x2, x1, x16
	bit v0.16b, v17.16b, v18.16b
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	bit v1.16b, v16.16b, v18.16b
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x1, x8
	ldp q17, q16, [x30, #800]
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	bit v2.16b, v17.16b, v18.16b
	umulh x2, x1, x10
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	ldp q17, q16, [x30, #832]
	adc x4, x4, x2
	ldr x1, [x27, #80]
	mul x2, x1, x8
	adds x12, x12, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	bit v5.16b, v16.16b, v18.16b
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	cmeq v18.2d, v19.2d, v24.2d
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	add v19.2d, v19.2d, v20.2d
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	ldp q17, q16, [x30, #864]
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	adcs x15, x15, x2
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	bit v1.16b, v16.16b, v18.16b
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x5, x2
	ldr x1, [x27, #88]
	ldp q17, q16, [x30, #896]
	mul x2, x1, x8
	adds x13, x13, x2
	mul x2, x1, x9
	bit v2.16b, v17.16b, v18.16b
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	bit v3.16b, v16.16b, v18.16b
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	ldp q17, q16, [x30, #928]
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	bit v4.16b, v17.16b, v18.16b
	adds x14, x14, x2
	umulh x2, x1, x9
	adcs x15, x15, x2
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	add x30, x30, #960
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	umulh x2, x1, x25
	cmeq v18.2d, v19.2d, v24.2d
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	add v19.2d, v19.2d, v20.2d
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	ldp q17, q16, [x30, #0]
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	bit v0.16b, v17.16b, v18.16b
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	bit v1.16b, v16.16b, v18.16b
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	ldp q17, q16, [x30, #32]
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	bit v2.16b, v17.16b, v18.16b
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	bit v3.16b, v16.16b, v18.16b
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	ldp q17, q16, [x30, #64]
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	bit v4.16b, v17.16b, v18.16b
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	bit v5.16b, v16.16b, v18.16b
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	cmeq v18.2d, v19.2d, v24.2d
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	add v19.2d, v19.2d, v20.2d
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	ldp q17, q16, [x30, #96]
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	bit v0.16b, v17.16b, v18.16b
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	bit v1.16b, v16.16b, v18.16b
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	ldp q17, q16, [x30, #128]
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	bit v2.16b, v17.16b, v18.16b
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	bit v3.16b, v16.16b, v18.16b
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	ldp q17, q16, [x30, #160]
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	bit v4.16b, v17.16b, v18.16b
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	bit v5.16b, v16.16b, v18.16b
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	cmeq v18.2d, v19.2d, v24.2d
	stp x17, x22, [x27, #144]
	stp x23, x11, [x27, #160]
	stp x12, x13, [x27, #176]
	add v19.2d, v19.2d, v20.2d
	movz x7, #0, lsl #0
	ldp x17, x22, [x27, #96]
	ldp x23, x11, [x27, #112]
	ldp x12, x13, [x27, #128]
	ldp q17, q16, [x30, #192]
	ldp x1, x2, [x0, #0]
	ldp x8, x9, [x0, #16]
	ldp x10, x16, [x0, #32]
	bit v0.16b, v17.16b, v18.16b
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	bit v1.16b, v16.16b, v18.16b
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbc x24, x7, x7
	ldp q17, q16, [x30, #224]
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	bit v2.16b, v17.16b, v18.16b
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	bit v3.16b, v16.16b, v18.16b
	adcs x12, x12, x24
	adcs x13, x13, x24
	stp x17, x22, [x27, #96]
	ldp q17, q16, [x30, #256]
	stp x23, x11, [x27, #112]
	stp x12, x13, [x27, #128]
	movz x7, #0, lsl #0
	ldp x17, x22, [x0, #48]
	bit v4.16b, v17.16b, v18.16b
	ldp x23, x11, [x0, #64]
	ldp x12, x13, [x0, #80]
	ldp x1, x2, [x27, #144]
	bit v5.16b, v16.16b, v18.16b
	ldp x8, x9, [x27, #160]
	ldp x10, x16, [x27, #176]
	subs x17, x17, x1
	sbcs x22, x22, x2
	cmeq v18.2d, v19.2d, v24.2d
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	add v19.2d, v19.2d, v20.2d
	sbcs x13, x13, x16
	sbc x24, x7, x7
	lsr x14, x24, #32
	ldp q17, q16, [x30, #288]
	lsl x15, x24, #32
	add x21, x24, x24
	adds x17, x17, x14
	adcs x22, x22, x15
	bit v0.16b, v17.16b, v18.16b
	adcs x23, x23, x21
	adcs x11, x11, x24
	adcs x12, x12, x24
	bit v1.16b, v16.16b, v18.16b
	adcs x13, x13, x24
	stp x17, x22, [x27, #144]
	stp x23, x11, [x27, #160]
	stp x12, x13, [x27, #176]
	ldp q17, q16, [x30, #320]
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #96]
	ldp x10, x16, [x27, #112]
	bit v2.16b, v17.16b, v18.16b
	ldp x24, x25, [x27, #128]
	mul x22, x8, x9
	mul x23, x8, x10
	mul x11, x8, x16
	bit v3.16b, v16.16b, v18.16b
	mul x12, x8, x24
	mul x13, x8, x25
	umulh x2, x8, x9
	ldp q17, q16, [x30, #352]
	adds x23, x23, x2
	umulh x2, x8, x10
	adcs x11, x11, x2
	umulh x2, x8, x16
	bit v4.16b, v17.16b, v18.16b
	adcs x12, x12, x2
	umulh x2, x8, x24
	adcs x13, x13, x2
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x8, x25
	adc x14, x2, x7
	mul x2, x9, x10
	cmeq v18.2d, v19.2d, v24.2d
	adds x11, x11, x2
	mul x2, x9, x16
	adcs x12, x12, x2
	mul x2, x9, x24
	add v19.2d, v19.2d, v20.2d
	adcs x13, x13, x2
	mul x2, x9, x25
	adcs x14, x14, x2
	ldp q17, q16, [x30, #384]
	adc x15, x7, x7
	umulh x2, x9, x10
	adds x12, x12, x2
	umulh x2, x9, x16
	bit v0.16b, v17.16b, v18.16b
	adcs x13, x13, x2
	umulh x2, x9, x24
	adcs x14, x14, x2
	bit v1.16b, v16.16b, v18.16b
	umulh x2, x9, x25
	adc x15, x15, x2
	mul x2, x10, x16
	adds x13, x13, x2
	ldp q17, q16, [x30, #416]
	mul x2, x10, x24
	adcs x14, x14, x2
	mul x2, x10, x25
	bit v2.16b, v17.16b, v18.16b
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x10, x16
	adds x14, x14, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x10, x24
	adcs x15, x15, x2
	umulh x2, x10, x25
	ldp q17, q16, [x30, #448]
	adc x21, x21, x2
	mul x2, x16, x24
	adds x15, x15, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x16, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x16, x24
	bit v5.16b, v16.16b, v18.16b
	adds x21, x21, x2
	umulh x2, x16, x25
	adc x4, x4, x2
	cmeq v18.2d, v19.2d, v24.2d
	mul x2, x24, x25
	adds x4, x4, x2
	umulh x2, x24, x25
	adc x5, x2, x7
	add v19.2d, v19.2d, v20.2d
	adds x22, x22, x22
	adcs x23, x23, x23
	adcs x11, x11, x11
	ldp q17, q16, [x30, #480]
	adcs x12, x12, x12
	adcs x13, x13, x13
	adcs x14, x14, x14
	adcs x15, x15, x15
	bit v0.16b, v17.16b, v18.16b
	adcs x21, x21, x21
	adcs x4, x4, x4
	adcs x5, x5, x5
	bit v1.16b, v16.16b, v18.16b
	adc x6, x7, x7
	mul x17, x8, x8
	umulh x2, x8, x8
	adds x22, x22, x2
	ldp q17, q16, [x30, #512]
	mul x2, x9, x9
	adcs x23, x23, x2
	umulh x2, x9, x9
	bit v2.16b, v17.16b, v18.16b
	adcs x11, x11, x2
	mul x2, x10, x10
	adcs x12, x12, x2
	umulh x2, x10, x10
	bit v3.16b, v16.16b, v18.16b
	adcs x13, x13, x2
	mul x2, x16, x16
	adcs x14, x14, x2
	ldp q17, q16, [x30, #544]
	umulh x2, x16, x16
	adcs x15, x15, x2
	mul x2, x24, x24
	bit v4.16b, v17.16b, v18.16b
	adcs x21, x21, x2
	umulh x2, x24, x24
	adcs x4, x4, x2
	mul x2, x25, x25
	bit v5.16b, v16.16b, v18.16b
	adcs x5, x5, x2
	umulh x2, x25, x25
	adc x6, x6, x2
	cmeq v18.2d, v19.2d, v24.2d
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	add v19.2d, v19.2d, v20.2d
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	ldp q17, q16, [x30, #576]
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	bit v0.16b, v17.16b, v18.16b
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	bit v1.16b, v16.16b, v18.16b
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	ldp q17, q16, [x30, #608]
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	bit v2.16b, v17.16b, v18.16b
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	bit v3.16b, v16.16b, v18.16b
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	ldp q17, q16, [x30, #640]
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	bit v4.16b, v17.16b, v18.16b
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	bit v5.16b, v16.16b, v18.16b
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	cmeq v18.2d, v19.2d, v24.2d
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	add v19.2d, v19.2d, v20.2d
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	ldp q17, q16, [x30, #672]
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	bit v0.16b, v17.16b, v18.16b
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	bit v1.16b, v16.16b, v18.16b
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	ldp q17, q16, [x30, #704]
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	bit v2.16b, v17.16b, v18.16b
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	bit v3.16b, v16.16b, v18.16b
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	ldp q17, q16, [x30, #736]
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	bit v4.16b, v17.16b, v18.16b
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	bit v5.16b, v16.16b, v18.16b
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x0, #288]
	cmeq v18.2d, v19.2d, v24.2d
	stp x23, x11, [x0, #304]
	stp x12, x13, [x0, #320]
	movz x7, #0, lsl #0
	ldp x8, x9, [x0, #288]
	add v19.2d, v19.2d, v20.2d
	ldp x10, x16, [x0, #304]
	ldp x24, x25, [x0, #320]
	ldr x1, [x27, #96]
	ldp q17, q16, [x30, #768]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	bit v0.16b, v17.16b, v18.16b
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	bit v1.16b, v16.16b, v18.16b
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	ldp q17, q16, [x30, #800]
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	bit v2.16b, v17.16b, v18.16b
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	bit v3.16b, v16.16b, v18.16b
	adc x14, x2, x7
	ldr x1, [x27, #104]
	mul x2, x1, x8
	adds x22, x22, x2
	ldp q17, q16, [x30, #832]
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	bit v4.16b, v17.16b, v18.16b
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	bit v5.16b, v16.16b, v18.16b
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	cmeq v18.2d, v19.2d, v24.2d
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	add v19.2d, v19.2d, v20.2d
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	ldp q17, q16, [x30, #864]
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	bit v0.16b, v17.16b, v18.16b
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x27, #112]
	bit v1.16b, v16.16b, v18.16b
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	ldp q17, q16, [x30, #896]
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	bit v2.16b, v17.16b, v18.16b
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	bit v3.16b, v16.16b, v18.16b
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	ldp q17, q16, [x30, #928]
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	bit v4.16b, v17.16b, v18.16b
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	bit v5.16b, v16.16b, v18.16b
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	add x30, x30, #960
	adc x21, x21, x2
	ldr x1, [x27, #120]
	mul x2, x1, x8
	cmeq v18.2d, v19.2d, v24.2d
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	add v19.2d, v19.2d, v20.2d
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	ldp q17, q16, [x30, #0]
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	bit v0.16b, v17.16b, v18.16b
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	bit v1.16b, v16.16b, v18.16b
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	ldp q17, q16, [x30, #32]
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	bit v2.16b, v17.16b, v18.16b
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	bit v3.16b, v16.16b, v18.16b
	ldr x1, [x27, #128]
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	ldp q17, q16, [x30, #64]
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	bit v5.16b, v16.16b, v18.16b
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	cmeq v18.2d, v19.2d, v24.2d
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	add v19.2d, v19.2d, v20.2d
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	ldp q17, q16, [x30, #96]
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	bit v0.16b, v17.16b, v18.16b
	adc x5, x5, x2
	ldr x1, [x27, #136]
	mul x2, x1, x8
	bit v1.16b, v16.16b, v18.16b
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	ldp q17, q16, [x30, #128]
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	bit v2.16b, v17.16b, v18.16b
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	bit v3.16b, v16.16b, v18.16b
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	ldp q17, q16, [x30, #160]
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	bit v4.16b, v17.16b, v18.16b
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	bit v5.16b, v16.16b, v18.16b
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	cmeq v18.2d, v19.2d, v24.2d
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	add v19.2d, v19.2d, v20.2d
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	ldp q17, q16, [x30, #192]
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	bit v0.16b, v17.16b, v18.16b
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	bit v1.16b, v16.16b, v18.16b
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	ldp q17, q16, [x30, #224]
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	bit v2.16b, v17.16b, v18.16b
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	bit v3.16b, v16.16b, v18.16b
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	ldp q17, q16, [x30, #256]
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	bit v4.16b, v17.16b, v18.16b
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	bit v5.16b, v16.16b, v18.16b
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	cmeq v18.2d, v19.2d, v24.2d
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	add v19.2d, v19.2d, v20.2d
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	ldp q17, q16, [x30, #288]
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	bit v0.16b, v17.16b, v18.16b
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	bit v1.16b, v16.16b, v18.16b
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	ldp q17, q16, [x30, #320]
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	bit v2.16b, v17.16b, v18.16b
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	bit v3.16b, v16.16b, v18.16b
	subs x17, x14, x17
	sbcs x22, x15, x22
	sbcs x23, x21, x23
	sbcs x11, x24, x11
	ldp q17, q16, [x30, #352]
	sbcs x12, x24, x12
	sbcs x13, x24, x13
	sbc x24, x7, x6
	bit v4.16b, v17.16b, v18.16b
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	bit v5.16b, v16.16b, v18.16b
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	cmeq v18.2d, v19.2d, v24.2d
	adcs x12, x12, x24
	adcs x13, x13, x24
	stp x17, x22, [x27, #96]
	add v19.2d, v19.2d, v20.2d
	stp x23, x11, [x27, #112]
	stp x12, x13, [x27, #128]
	movz x7, #0, lsl #0
	ldp x8, x9, [x0, #288]
	ldp q17, q16, [x30, #384]
	ldp x10, x16, [x0, #304]
	ldp x24, x25, [x0, #320]
	ldr x1, [x0, #0]
	bit v0.16b, v17.16b, v18.16b
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	bit v1.16b, v16.16b, v18.16b
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	ldp q17, q16, [x30, #416]
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	bit v2.16b, v17.16b, v18.16b
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	ldp q17, q16, [x30, #448]
	adc x14, x2, x7
	ldr x1, [x0, #8]
	mul x2, x1, x8
	adds x22, x22, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	bit v5.16b, v16.16b, v18.16b
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	cmeq v18.2d, v19.2d, v24.2d
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	add v19.2d, v19.2d, v20.2d
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	ldp q17, q16, [x30, #480]
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	bit v1.16b, v16.16b, v18.16b
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x0, #16]
	ldp q17, q16, [x30, #512]
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	bit v2.16b, v17.16b, v18.16b
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	bit v3.16b, v16.16b, v18.16b
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	ldp q17, q16, [x30, #544]
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	bit v4.16b, v17.16b, v18.16b
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	cmeq v18.2d, v19.2d, v24.2d
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	add v19.2d, v19.2d, v20.2d
	adc x21, x21, x2
	ldr x1, [x0, #24]
	mul x2, x1, x8
	adds x11, x11, x2
	ldp q17, q16, [x30, #576]
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	bit v0.16b, v17.16b, v18.16b
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	bit v1.16b, v16.16b, v18.16b
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	ldp q17, q16, [x30, #608]
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	bit v2.16b, v17.16b, v18.16b
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	ldp q17, q16, [x30, #640]
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x0, #32]
	bit v4.16b, v17.16b, v18.16b
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	bit v5.16b, v16.16b, v18.16b
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	cmeq v18.2d, v19.2d, v24.2d
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	add v19.2d, v19.2d, v20.2d
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	ldp q17, q16, [x30, #672]
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	bit v1.16b, v16.16b, v18.16b
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	ldp q17, q16, [x30, #704]
	adc x5, x5, x2
	ldr x1, [x0, #40]
	mul x2, x1, x8
	bit v2.16b, v17.16b, v18.16b
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	bit v3.16b, v16.16b, v18.16b
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	ldp q17, q16, [x30, #736]
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	bit v4.16b, v17.16b, v18.16b
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	cmeq v18.2d, v19.2d, v24.2d
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	add v19.2d, v19.2d, v20.2d
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	ldp q17, q16, [x30, #768]
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	bit v0.16b, v17.16b, v18.16b
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	bit v1.16b, v16.16b, v18.16b
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	ldp q17, q16, [x30, #800]
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	bit v2.16b, v17.16b, v18.16b
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	bit v3.16b, v16.16b, v18.16b
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	ldp q17, q16, [x30, #832]
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	bit v4.16b, v17.16b, v18.16b
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	bit v5.16b, v16.16b, v18.16b
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	cmeq v18.2d, v19.2d, v24.2d
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	add v19.2d, v19.2d, v20.2d
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	ldp q17, q16, [x30, #864]
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	bit v0.16b, v17.16b, v18.16b
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	bit v1.16b, v16.16b, v18.16b
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	ldp q17, q16, [x30, #896]
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	bit v2.16b, v17.16b, v18.16b
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	bit v3.16b, v16.16b, v18.16b
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	ldp q17, q16, [x30, #928]
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	bit v4.16b, v17.16b, v18.16b
	subs x17, x14, x17
	sbcs x22, x15, x22
	sbcs x23, x21, x23
	sbcs x11, x24, x11
	bit v5.16b, v16.16b, v18.16b
	sbcs x12, x24, x12
	sbcs x13, x24, x13
	sbc x24, x7, x6
	add x30, x30, #960
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x17, x17, x14
	cmeq v18.2d, v19.2d, v24.2d
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	add v19.2d, v19.2d, v20.2d
	adcs x12, x12, x24
	adcs x13, x13, x24
	stp x17, x22, [x0, #240]
	stp x23, x11, [x0, #256]
	ldp q17, q16, [x30, #0]
	stp x12, x13, [x0, #272]
	movz x7, #0, lsl #0
	ldp x8, x9, [x0, #288]
	bit v0.16b, v17.16b, v18.16b
	ldp x10, x16, [x0, #304]
	ldp x24, x25, [x0, #320]
	ldr x1, [x0, #96]
	mul x17, x1, x8
	bit v1.16b, v16.16b, v18.16b
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	ldp q17, q16, [x30, #32]
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	bit v2.16b, v17.16b, v18.16b
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	bit v3.16b, v16.16b, v18.16b
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	ldp q17, q16, [x30, #64]
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	bit v4.16b, v17.16b, v18.16b
	ldr x1, [x0, #104]
	mul x2, x1, x8
	adds x22, x22, x2
	bit v5.16b, v16.16b, v18.16b
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	cmeq v18.2d, v19.2d, v24.2d
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	add v19.2d, v19.2d, v20.2d
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	ldp q17, q16, [x30, #96]
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	bit v0.16b, v17.16b, v18.16b
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	bit v1.16b, v16.16b, v18.16b
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	ldp q17, q16, [x30, #128]
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x0, #112]
	bit v2.16b, v17.16b, v18.16b
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	bit v3.16b, v16.16b, v18.16b
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	ldp q17, q16, [x30, #160]
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	bit v4.16b, v17.16b, v18.16b
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	bit v5.16b, v16.16b, v18.16b
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	cmeq v18.2d, v19.2d, v24.2d
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	add v19.2d, v19.2d, v20.2d
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	ldp q17, q16, [x30, #192]
	adc x21, x21, x2
	ldr x1, [x0, #120]
	mul x2, x1, x8
	adds x11, x11, x2
	bit v0.16b, v17.16b, v18.16b
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	bit v1.16b, v16.16b, v18.16b
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	ldp q17, q16, [x30, #224]
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	bit v2.16b, v17.16b, v18.16b
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	bit v3.16b, v16.16b, v18.16b
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	ldp q17, q16, [x30, #256]
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	bit v4.16b, v17.16b, v18.16b
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x0, #128]
	bit v5.16b, v16.16b, v18.16b
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	cmeq v18.2d, v19.2d, v24.2d
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	add v19.2d, v19.2d, v20.2d
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	ldp q17, q16, [x30, #288]
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	bit v0.16b, v17.16b, v18.16b
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	bit v1.16b, v16.16b, v18.16b
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	ldp q17, q16, [x30, #320]
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	bit v2.16b, v17.16b, v18.16b
	adc x5, x5, x2
	ldr x1, [x0, #136]
	mul x2, x1, x8
	adds x13, x13, x2
	bit v3.16b, v16.16b, v18.16b
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	ldp q17, q16, [x30, #352]
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	bit v5.16b, v16.16b, v18.16b
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	cmeq v18.2d, v19.2d, v24.2d
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	add v19.2d, v19.2d, v20.2d
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	ldp q17, q16, [x30, #384]
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	extr x24, x7, x6, #32
	bit v0.16b, v17.16b, v18.16b
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	bit v1.16b, v16.16b, v18.16b
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	ldp q17, q16, [x30, #416]
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	bit v2.16b, v17.16b, v18.16b
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	bit v3.16b, v16.16b, v18.16b
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	ldp q17, q16, [x30, #448]
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	bit v4.16b, v17.16b, v18.16b
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	bit v5.16b, v16.16b, v18.16b
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	cmeq v18.2d, v19.2d, v24.2d
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	add v19.2d, v19.2d, v20.2d
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	ldp q17, q16, [x30, #480]
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	bit v0.16b, v17.16b, v18.16b
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	bit v1.16b, v16.16b, v18.16b
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	ldp q17, q16, [x30, #512]
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	bit v2.16b, v17.16b, v18.16b
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	bit v3.16b, v16.16b, v18.16b
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	ldp q17, q16, [x30, #544]
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	bit v4.16b, v17.16b, v18.16b
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	bit v5.16b, v16.16b, v18.16b
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	cmeq v18.2d, v19.2d, v24.2d
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	add v19.2d, v19.2d, v20.2d
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	ldp q17, q16, [x30, #576]
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x0, #96]
	bit v0.16b, v17.16b, v18.16b
	stp x23, x11, [x0, #112]
	stp x12, x13, [x0, #128]
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #96]
	bit v1.16b, v16.16b, v18.16b
	ldp x10, x16, [x27, #112]
	ldp x24, x25, [x27, #128]
	ldr x1, [x0, #144]
	ldp q17, q16, [x30, #608]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	bit v2.16b, v17.16b, v18.16b
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	bit v3.16b, v16.16b, v18.16b
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	ldp q17, q16, [x30, #640]
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	bit v4.16b, v17.16b, v18.16b
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	bit v5.16b, v16.16b, v18.16b
	ldr x1, [x0, #152]
	mul x2, x1, x8
	adds x22, x22, x2
	cmeq v18.2d, v19.2d, v24.2d
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	add v19.2d, v19.2d, v20.2d
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	ldp q17, q16, [x30, #672]
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	bit v0.16b, v17.16b, v18.16b
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	bit v1.16b, v16.16b, v18.16b
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	ldp q17, q16, [x30, #704]
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	bit v2.16b, v17.16b, v18.16b
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x0, #160]
	bit v3.16b, v16.16b, v18.16b
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	ldp q17, q16, [x30, #736]
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	bit v4.16b, v17.16b, v18.16b
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	bit v5.16b, v16.16b, v18.16b
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	cmeq v18.2d, v19.2d, v24.2d
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	add v19.2d, v19.2d, v20.2d
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	ldp q17, q16, [x30, #768]
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	bit v0.16b, v17.16b, v18.16b
	adc x21, x21, x2
	ldr x1, [x0, #168]
	mul x2, x1, x8
	adds x11, x11, x2
	bit v1.16b, v16.16b, v18.16b
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	ldp q17, q16, [x30, #800]
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	bit v2.16b, v17.16b, v18.16b
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	bit v3.16b, v16.16b, v18.16b
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	ldp q17, q16, [x30, #832]
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	bit v4.16b, v17.16b, v18.16b
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	bit v5.16b, v16.16b, v18.16b
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x0, #176]
	cmeq v18.2d, v19.2d, v24.2d
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	add v19.2d, v19.2d, v20.2d
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	ldp q17, q16, [x30, #864]
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	bit v0.16b, v17.16b, v18.16b
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	bit v1.16b, v16.16b, v18.16b
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	ldp q17, q16, [x30, #896]
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	bit v2.16b, v17.16b, v18.16b
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	bit v3.16b, v16.16b, v18.16b
	adc x5, x5, x2
	ldr x1, [x0, #184]
	mul x2, x1, x8
	ldp q17, q16, [x30, #928]
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	bit v4.16b, v17.16b, v18.16b
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	bit v5.16b, v16.16b, v18.16b
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	add x30, x30, #960
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	cmeq v18.2d, v19.2d, v24.2d
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	add v19.2d, v19.2d, v20.2d
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	ldp q17, q16, [x30, #0]
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	bit v0.16b, v17.16b, v18.16b
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	bit v1.16b, v16.16b, v18.16b
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	ldp q17, q16, [x30, #32]
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	bit v2.16b, v17.16b, v18.16b
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	bit v3.16b, v16.16b, v18.16b
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	ldp q17, q16, [x30, #64]
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	bit v4.16b, v17.16b, v18.16b
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	bit v5.16b, v16.16b, v18.16b
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	cmeq v18.2d, v19.2d, v24.2d
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	add v19.2d, v19.2d, v20.2d
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	ldp q17, q16, [x30, #96]
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	bit v0.16b, v17.16b, v18.16b
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	bit v1.16b, v16.16b, v18.16b
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	ldp q17, q16, [x30, #128]
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	bit v2.16b, v17.16b, v18.16b
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	bit v3.16b, v16.16b, v18.16b
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	ldp q17, q16, [x30, #160]
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	bit v4.16b, v17.16b, v18.16b
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	bit v5.16b, v16.16b, v18.16b
	subs x17, x14, x17
	sbcs x22, x15, x22
	sbcs x23, x21, x23
	sbcs x11, x24, x11
	cmeq v18.2d, v19.2d, v24.2d
	sbcs x12, x24, x12
	sbcs x13, x24, x13
	sbc x24, x7, x6
	add v19.2d, v19.2d, v20.2d
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x17, x17, x14
	ldp q17, q16, [x30, #192]
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	bit v0.16b, v17.16b, v18.16b
	adcs x12, x12, x24
	adcs x13, x13, x24
	stp x17, x22, [x0, #144]
	stp x23, x11, [x0, #160]
	bit v1.16b, v16.16b, v18.16b
	stp x12, x13, [x0, #176]
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #144]
	ldp q17, q16, [x30, #224]
	ldp x10, x16, [x27, #160]
	ldp x24, x25, [x27, #176]
	mul x22, x8, x9
	mul x23, x8, x10
	bit v2.16b, v17.16b, v18.16b
	mul x11, x8, x16
	mul x12, x8, x24
	mul x13, x8, x25
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x8, x9
	adds x23, x23, x2
	umulh x2, x8, x10
	ldp q17, q16, [x30, #256]
	adcs x11, x11, x2
	umulh x2, x8, x16
	adcs x12, x12, x2
	umulh x2, x8, x24
	bit v4.16b, v17.16b, v18.16b
	adcs x13, x13, x2
	umulh x2, x8, x25
	adc x14, x2, x7
	bit v5.16b, v16.16b, v18.16b
	mul x2, x9, x10
	adds x11, x11, x2
	mul x2, x9, x16
	adcs x12, x12, x2
	cmeq v18.2d, v19.2d, v24.2d
	mul x2, x9, x24
	adcs x13, x13, x2
	mul x2, x9, x25
	add v19.2d, v19.2d, v20.2d
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x9, x10
	adds x12, x12, x2
	ldp q17, q16, [x30, #288]
	umulh x2, x9, x16
	adcs x13, x13, x2
	umulh x2, x9, x24
	bit v0.16b, v17.16b, v18.16b
	adcs x14, x14, x2
	umulh x2, x9, x25
	adc x15, x15, x2
	mul x2, x10, x16
	bit v1.16b, v16.16b, v18.16b
	adds x13, x13, x2
	mul x2, x10, x24
	adcs x14, x14, x2
	ldp q17, q16, [x30, #320]
	mul x2, x10, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	bit v2.16b, v17.16b, v18.16b
	umulh x2, x10, x16
	adds x14, x14, x2
	umulh x2, x10, x24
	adcs x15, x15, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x10, x25
	adc x21, x21, x2
	mul x2, x16, x24
	ldp q17, q16, [x30, #352]
	adds x15, x15, x2
	mul x2, x16, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	bit v4.16b, v17.16b, v18.16b
	umulh x2, x16, x24
	adds x21, x21, x2
	umulh x2, x16, x25
	bit v5.16b, v16.16b, v18.16b
	adc x4, x4, x2
	mul x2, x24, x25
	adds x4, x4, x2
	umulh x2, x24, x25
	cmeq v18.2d, v19.2d, v24.2d
	adc x5, x2, x7
	adds x22, x22, x22
	adcs x23, x23, x23
	add v19.2d, v19.2d, v20.2d
	adcs x11, x11, x11
	adcs x12, x12, x12
	adcs x13, x13, x13
	adcs x14, x14, x14
	ldp q17, q16, [x30, #384]
	adcs x15, x15, x15
	adcs x21, x21, x21
	adcs x4, x4, x4
	bit v0.16b, v17.16b, v18.16b
	adcs x5, x5, x5
	adc x6, x7, x7
	mul x17, x8, x8
	bit v1.16b, v16.16b, v18.16b
	umulh x2, x8, x8
	adds x22, x22, x2
	mul x2, x9, x9
	adcs x23, x23, x2
	ldp q17, q16, [x30, #416]
	umulh x2, x9, x9
	adcs x11, x11, x2
	mul x2, x10, x10
	bit v2.16b, v17.16b, v18.16b
	adcs x12, x12, x2
	umulh x2, x10, x10
	adcs x13, x13, x2
	mul x2, x16, x16
	bit v3.16b, v16.16b, v18.16b
	adcs x14, x14, x2
	umulh x2, x16, x16
	adcs x15, x15, x2
	ldp q17, q16, [x30, #448]
	mul x2, x24, x24
	adcs x21, x21, x2
	umulh x2, x24, x24
	adcs x4, x4, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x25, x25
	adcs x5, x5, x2
	umulh x2, x25, x25
	bit v5.16b, v16.16b, v18.16b
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	cmeq v18.2d, v19.2d, v24.2d
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	add v19.2d, v19.2d, v20.2d
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	ldp q17, q16, [x30, #480]
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	bit v0.16b, v17.16b, v18.16b
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	bit v1.16b, v16.16b, v18.16b
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	ldp q17, q16, [x30, #512]
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	bit v2.16b, v17.16b, v18.16b
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	bit v3.16b, v16.16b, v18.16b
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	ldp q17, q16, [x30, #544]
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	bit v4.16b, v17.16b, v18.16b
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	bit v5.16b, v16.16b, v18.16b
	sbcs x3, x3, x7
	ldp x1, x2, [x0, #240]
	ldp x8, x9, [x0, #256]
	ldp x10, x16, [x0, #272]
	cmeq v18.2d, v19.2d, v24.2d
	adds x1, x1, x1
	adcs x2, x2, x2
	adcs x8, x8, x8
	add v19.2d, v19.2d, v20.2d
	adcs x9, x9, x9
	adcs x10, x10, x10
	adcs x16, x16, x16
	ldp q17, q16, [x30, #576]
	adc x24, x7, x7
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	bit v0.16b, v17.16b, v18.16b
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	bit v1.16b, v16.16b, v18.16b
	adcs x25, x25, x24
	adcs x6, x6, x7
	adcs x3, x3, x7
	extr x8, x3, x6, #32
	ldp q17, q16, [x30, #608]
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	bit v2.16b, v17.16b, v18.16b
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	bit v3.16b, v16.16b, v18.16b
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	ldp q17, q16, [x30, #640]
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	bit v4.16b, v17.16b, v18.16b
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	bit v5.16b, v16.16b, v18.16b
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	cmeq v18.2d, v19.2d, v24.2d
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	add v19.2d, v19.2d, v20.2d
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	ldp q17, q16, [x30, #672]
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	bit v0.16b, v17.16b, v18.16b
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	bit v1.16b, v16.16b, v18.16b
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x0, #0]
	stp x23, x11, [x0, #16]
	ldp q17, q16, [x30, #704]
	stp x12, x13, [x0, #32]
	movz x7, #0, lsl #0
	ldp x17, x22, [x0, #0]
	bit v2.16b, v17.16b, v18.16b
	ldp x23, x11, [x0, #16]
	ldp x12, x13, [x0, #32]
	ldp x1, x2, [x27, #96]
	ldp x8, x9, [x27, #112]
	bit v3.16b, v16.16b, v18.16b
	ldp x10, x16, [x27, #128]
	adds x17, x17, x1
	adcs x22, x22, x2
	ldp q17, q16, [x30, #736]
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	bit v4.16b, v17.16b, v18.16b
	adcs x13, x13, x16
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	bit v5.16b, v16.16b, v18.16b
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	cmeq v18.2d, v19.2d, v24.2d
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	add v19.2d, v19.2d, v20.2d
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	ldp q17, q16, [x30, #768]
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	bit v0.16b, v17.16b, v18.16b
	csel x13, x16, x13, hs
	stp x17, x22, [x0, #0]
	stp x23, x11, [x0, #16]
	bit v1.16b, v16.16b, v18.16b
	stp x12, x13, [x0, #32]
	movz x7, #0, lsl #0
	ldp x17, x22, [x0, #0]
	ldp x23, x11, [x0, #16]
	ldp q17, q16, [x30, #800]
	ldp x12, x13, [x0, #32]
	ldp x1, x2, [x0, #240]
	ldp x8, x9, [x0, #256]
	bit v2.16b, v17.16b, v18.16b
	ldp x10, x16, [x0, #272]
	adds x17, x17, x1
	adcs x22, x22, x2
	bit v3.16b, v16.16b, v18.16b
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	ldp q17, q16, [x30, #832]
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	bit v4.16b, v17.16b, v18.16b
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	bit v5.16b, v16.16b, v18.16b
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	cmeq v18.2d, v19.2d, v24.2d
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	add v19.2d, v19.2d, v20.2d
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	ldp q17, q16, [x30, #864]
	csel x13, x16, x13, hs
	stp x17, x22, [x0, #240]
	stp x23, x11, [x0, #256]
	stp x12, x13, [x0, #272]
	bit v0.16b, v17.16b, v18.16b
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #96]
	ldp x10, x16, [x27, #112]
	bit v1.16b, v16.16b, v18.16b
	ldp x24, x25, [x27, #128]
	ldr x1, [x0, #48]
	mul x17, x1, x8
	ldp q17, q16, [x30, #896]
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	bit v2.16b, v17.16b, v18.16b
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	ldp q17, q16, [x30, #928]
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x24
	bit v4.16b, v17.16b, v18.16b
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x0, #56]
	bit v5.16b, v16.16b, v18.16b
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	add x30, x30, #960
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	cmeq v18.2d, v19.2d, v24.2d
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	add v19.2d, v19.2d, v20.2d
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	ldp q17, q16, [x30, #0]
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x10
	adcs x12, x12, x2
	umulh x2, x1, x16
	bit v1.16b, v16.16b, v18.16b
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	ldp q17, q16, [x30, #32]
	adc x15, x15, x2
	ldr x1, [x0, #64]
	mul x2, x1, x8
	bit v2.16b, v17.16b, v18.16b
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	bit v3.16b, v16.16b, v18.16b
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	ldp q17, q16, [x30, #64]
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	bit v4.16b, v17.16b, v18.16b
	adc x21, x7, x7
	umulh x2, x1, x8
	adds x11, x11, x2
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	cmeq v18.2d, v19.2d, v24.2d
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	add v19.2d, v19.2d, v20.2d
	adcs x15, x15, x2
	umulh x2, x1, x25
	adc x21, x21, x2
	ldp q17, q16, [x30, #96]
	ldr x1, [x0, #72]
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	bit v0.16b, v17.16b, v18.16b
	adcs x12, x12, x2
	mul x2, x1, x10
	adcs x13, x13, x2
	bit v1.16b, v16.16b, v18.16b
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	ldp q17, q16, [x30, #128]
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	bit v2.16b, v17.16b, v18.16b
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x1, x10
	adcs x14, x14, x2
	umulh x2, x1, x16
	ldp q17, q16, [x30, #160]
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	bit v4.16b, v17.16b, v18.16b
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x0, #80]
	mul x2, x1, x8
	bit v5.16b, v16.16b, v18.16b
	adds x12, x12, x2
	mul x2, x1, x9
	adcs x13, x13, x2
	cmeq v18.2d, v19.2d, v24.2d
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	add v19.2d, v19.2d, v20.2d
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	ldp q17, q16, [x30, #192]
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	bit v1.16b, v16.16b, v18.16b
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	ldp q17, q16, [x30, #224]
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x5, x2
	bit v2.16b, v17.16b, v18.16b
	ldr x1, [x0, #88]
	mul x2, x1, x8
	adds x13, x13, x2
	bit v3.16b, v16.16b, v18.16b
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	ldp q17, q16, [x30, #256]
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x24
	bit v4.16b, v17.16b, v18.16b
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x1, x8
	adds x14, x14, x2
	umulh x2, x1, x9
	cmeq v18.2d, v19.2d, v24.2d
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	add v19.2d, v19.2d, v20.2d
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	ldp q17, q16, [x30, #288]
	umulh x2, x1, x25
	adc x6, x6, x2
	stp x17, x22, [x0, #384]
	stp x23, x11, [x0, #400]
	bit v0.16b, v17.16b, v18.16b
	stp x12, x13, [x0, #416]
	stp x14, x15, [x0, #432]
	stp x21, x4, [x0, #448]
	bit v1.16b, v16.16b, v18.16b
	stp x5, x6, [x0, #464]
	movz x7, #0, lsl #0
	ldp x8, x9, [x0, #240]
	ldp q17, q16, [x30, #320]
	ldp x10, x16, [x0, #256]
	ldp x24, x25, [x0, #272]
	ldr x1, [x27, #144]
	mul x17, x1, x8
	bit v2.16b, v17.16b, v18.16b
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	bit v3.16b, v16.16b, v18.16b
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	ldp q17, q16, [x30, #352]
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	bit v4.16b, v17.16b, v18.16b
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x24
	bit v5.16b, v16.16b, v18.16b
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	cmeq v18.2d, v19.2d, v24.2d
	ldr x1, [x27, #152]
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	add v19.2d, v19.2d, v20.2d
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	ldp q17, q16, [x30, #384]
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	bit v0.16b, v17.16b, v18.16b
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	bit v1.16b, v16.16b, v18.16b
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	ldp q17, q16, [x30, #416]
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	umulh x2, x1, x16
	bit v2.16b, v17.16b, v18.16b
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x27, #160]
	mul x2, x1, x8
	ldp q17, q16, [x30, #448]
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	bit v5.16b, v16.16b, v18.16b
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	cmeq v18.2d, v19.2d, v24.2d
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	add v19.2d, v19.2d, v20.2d
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	ldp q17, q16, [x30, #480]
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adc x21, x21, x2
	bit v1.16b, v16.16b, v18.16b
	ldr x1, [x27, #168]
	mul x2, x1, x8
	adds x11, x11, x2
	ldp q17, q16, [x30, #512]
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	adcs x13, x13, x2
	bit v2.16b, v17.16b, v18.16b
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	bit v3.16b, v16.16b, v18.16b
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	ldp q17, q16, [x30, #544]
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	bit v4.16b, v17.16b, v18.16b
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	bit v5.16b, v16.16b, v18.16b
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	cmeq v18.2d, v19.2d, v24.2d
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x27, #176]
	add v19.2d, v19.2d, v20.2d
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	adcs x13, x13, x2
	ldp q17, q16, [x30, #576]
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	bit v0.16b, v17.16b, v18.16b
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	bit v1.16b, v16.16b, v18.16b
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	ldp q17, q16, [x30, #608]
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	bit v2.16b, v17.16b, v18.16b
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	bit v3.16b, v16.16b, v18.16b
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	ldp q17, q16, [x30, #640]
	adc x5, x5, x2
	ldr x1, [x27, #184]
	mul x2, x1, x8
	adds x13, x13, x2
	bit v4.16b, v17.16b, v18.16b
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	bit v5.16b, v16.16b, v18.16b
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x24
	cmeq v18.2d, v19.2d, v24.2d
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	add v19.2d, v19.2d, v20.2d
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	umulh x2, x1, x9
	ldp q17, q16, [x30, #672]
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	bit v0.16b, v17.16b, v18.16b
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	bit v1.16b, v16.16b, v18.16b
	umulh x2, x1, x25
	adc x6, x6, x2
	ldp x1, x2, [x0, #384]
	ldp q17, q16, [x30, #704]
	ldp x8, x9, [x0, #400]
	ldp x10, x16, [x0, #416]
	adds x17, x17, x1
	bit v2.16b, v17.16b, v18.16b
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	bit v3.16b, v16.16b, v18.16b
	adcs x13, x13, x16
	ldp x1, x2, [x0, #432]
	ldp x8, x9, [x0, #448]
	ldp q17, q16, [x30, #736]
	ldp x10, x16, [x0, #464]
	adcs x14, x14, x1
	adcs x15, x15, x2
	adcs x21, x21, x8
	bit v4.16b, v17.16b, v18.16b
	adcs x4, x4, x9
	adcs x5, x5, x10
	adcs x6, x6, x16
	bit v5.16b, v16.16b, v18.16b
	adc x20, x7, x7
	extr x24, x20, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	cmeq v18.2d, v19.2d, v24.2d
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	add v19.2d, v19.2d, v20.2d
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	ldp q17, q16, [x30, #768]
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	bit v0.16b, v17.16b, v18.16b
	adc x25, x20, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	bit v1.16b, v16.16b, v18.16b
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	ldp q17, q16, [x30, #800]
	adc x3, x20, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	bit v2.16b, v17.16b, v18.16b
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	bit v3.16b, v16.16b, v18.16b
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	ldp q17, q16, [x30, #832]
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	bit v4.16b, v17.16b, v18.16b
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	bit v5.16b, v16.16b, v18.16b
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	cmeq v18.2d, v19.2d, v24.2d
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	add v19.2d, v19.2d, v20.2d
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	ldp q17, q16, [x30, #864]
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	bit v0.16b, v17.16b, v18.16b
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	bit v1.16b, v16.16b, v18.16b
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	ldp q17, q16, [x30, #896]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	bit v2.16b, v17.16b, v18.16b
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	bit v3.16b, v16.16b, v18.16b
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	ldp q17, q16, [x30, #928]
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	bit v4.16b, v17.16b, v18.16b
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	bit v5.16b, v16.16b, v18.16b
	stp x17, x22, [x0, #48]
	stp x23, x11, [x0, #64]
	stp x12, x13, [x0, #80]
	umov x30, v29.d[0]
	ret
	.p2align 6

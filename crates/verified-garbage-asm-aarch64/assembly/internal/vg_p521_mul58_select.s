// The functions of `src/internal/vg_p521_mul58_select.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul58_select:
	mov v29.d[0], x27
	umov x27, v29.d[1]
	mul x25, x1, x10
	cmeq v18.2d, v19.2d, v24.2d
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	add v19.2d, v19.2d, v20.2d
	mul x16, x2, x11
	umulh x17, x2, x11
	ldr q17, [x27, #0]
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	bit v0.16b, v17.16b, v18.16b
	mul x16, x3, x12
	umulh x17, x3, x12
	ldr q17, [x27, #16]
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	bit v1.16b, v17.16b, v18.16b
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	ldr q17, [x27, #32]
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	bit v2.16b, v17.16b, v18.16b
	adc x26, x26, x17
	mul x16, x5, x14
	ldr q17, [x27, #48]
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	bit v3.16b, v17.16b, v18.16b
	adc x26, x26, x17
	mul x16, x6, x15
	ldr q17, [x27, #64]
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	bit v4.16b, v17.16b, v18.16b
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	ldr q17, [x27, #80]
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	bit v5.16b, v17.16b, v18.16b
	adds x25, x25, x16
	adc x26, x26, x17
	ldr q17, [x27, #96]
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	bit v6.16b, v17.16b, v18.16b
	adds x25, x25, x16
	adc x26, x26, x17
	ldr q17, [x27, #112]
	mul x16, x9, x21
	umulh x17, x9, x21
	bit v7.16b, v17.16b, v18.16b
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	ldr q17, [x27, #128]
	adds x25, x25, x25
	adc x26, x26, x26
	bit v16.16b, v17.16b, v18.16b
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	cmeq v18.2d, v19.2d, v24.2d
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	add v19.2d, v19.2d, v20.2d
	subs x25, x25, x16
	sbc x26, x26, x17
	ldr q17, [x27, #144]
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	bit v0.16b, v17.16b, v18.16b
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldr q17, [x27, #160]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	bit v1.16b, v17.16b, v18.16b
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldr q17, [x27, #176]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	bit v2.16b, v17.16b, v18.16b
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	ldr q17, [x27, #192]
	subs x25, x25, x16
	sbc x26, x26, x17
	bit v3.16b, v17.16b, v18.16b
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	ldr q17, [x27, #208]
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	bit v4.16b, v17.16b, v18.16b
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	ldr q17, [x27, #224]
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	bit v5.16b, v17.16b, v18.16b
	subs x25, x25, x16
	sbc x26, x26, x17
	ldr q17, [x27, #240]
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	bit v6.16b, v17.16b, v18.16b
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	ldr q17, [x27, #256]
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v7.16b, v17.16b, v18.16b
	adc x23, x23, x17
	add x16, x3, x8
	ldr q17, [x27, #272]
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v16.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	cmeq v18.2d, v19.2d, v24.2d
	add x16, x4, x7
	add x17, x13, x19
	add v19.2d, v19.2d, v20.2d
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #288]
	adc x23, x23, x17
	add x16, x5, x6
	bit v0.16b, v17.16b, v18.16b
	add x17, x14, x15
	mul x24, x16, x17
	ldr q17, [x27, #304]
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	bit v1.16b, v17.16b, v18.16b
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldr q17, [x27, #320]
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	bit v2.16b, v17.16b, v18.16b
	sbc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	ldr q17, [x27, #336]
	str x16, [x0, #1152]
	lsr x26, x23, #58
	bit v3.16b, v17.16b, v18.16b
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	ldr q17, [x27, #352]
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	bit v4.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x27, #368]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v5.16b, v17.16b, v18.16b
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	ldr q17, [x27, #384]
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v6.16b, v17.16b, v18.16b
	adc x23, x23, x17
	add x16, x5, x7
	ldr q17, [x27, #400]
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v7.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q17, [x27, #416]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	bit v16.16b, v17.16b, v18.16b
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	cmeq v18.2d, v19.2d, v24.2d
	umulh x17, x16, x17
	adds x22, x22, x24
	add v19.2d, v19.2d, v20.2d
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	ldr q17, [x27, #432]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	bit v0.16b, v17.16b, v18.16b
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	ldr q17, [x27, #448]
	extr x25, x23, x22, #58
	str x16, [x0, #1160]
	bit v1.16b, v17.16b, v18.16b
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	ldr q17, [x27, #464]
	add x17, x13, x21
	mul x24, x16, x17
	bit v2.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #480]
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	bit v3.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x27, #496]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v4.16b, v17.16b, v18.16b
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	ldr q17, [x27, #512]
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v5.16b, v17.16b, v18.16b
	adc x23, x23, x17
	extr x23, x23, x22, #63
	ldr q17, [x27, #528]
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	bit v6.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x27, #544]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v7.16b, v17.16b, v18.16b
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr q17, [x27, #560]
	adds x22, x22, x25
	adc x23, x23, x26
	bit v16.16b, v17.16b, v18.16b
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	cmeq v18.2d, v19.2d, v24.2d
	str x16, [x0, #1168]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	add v19.2d, v19.2d, v20.2d
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldr q17, [x27, #576]
	add x16, x5, x9
	add x17, x14, x21
	bit v0.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #592]
	adc x23, x23, x17
	add x16, x6, x8
	bit v1.16b, v17.16b, v18.16b
	add x17, x15, x20
	mul x24, x16, x17
	ldr q17, [x27, #608]
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	bit v2.16b, v17.16b, v18.16b
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldr q17, [x27, #624]
	add x16, x1, x4
	add x17, x10, x13
	bit v3.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #640]
	adc x23, x23, x17
	add x16, x2, x3
	bit v4.16b, v17.16b, v18.16b
	add x17, x11, x12
	mul x24, x16, x17
	ldr q17, [x27, #656]
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	bit v5.16b, v17.16b, v18.16b
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	ldr q17, [x27, #672]
	sbc x23, x23, x17
	adds x22, x22, x25
	bit v6.16b, v17.16b, v18.16b
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	ldr q17, [x27, #688]
	str x16, [x0, #1176]
	lsr x26, x23, #58
	bit v7.16b, v17.16b, v18.16b
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	ldr q17, [x27, #704]
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v16.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	cmeq v18.2d, v19.2d, v24.2d
	add x16, x7, x8
	add x17, x19, x20
	add v19.2d, v19.2d, v20.2d
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #720]
	adc x23, x23, x17
	extr x23, x23, x22, #63
	bit v0.16b, v17.16b, v18.16b
	lsl x22, x22, #1
	add x16, x1, x5
	ldr q17, [x27, #736]
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v1.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q17, [x27, #752]
	add x16, x2, x4
	add x17, x11, x13
	bit v2.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #768]
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	bit v3.16b, v17.16b, v18.16b
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr q17, [x27, #784]
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	bit v4.16b, v17.16b, v18.16b
	extr x25, x23, x22, #58
	str x16, [x0, #1184]
	ldr q17, [x27, #800]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	bit v5.16b, v17.16b, v18.16b
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	ldr q17, [x27, #816]
	add x17, x19, x21
	mul x24, x16, x17
	bit v6.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #832]
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	bit v7.16b, v17.16b, v18.16b
	add x16, x1, x6
	add x17, x10, x15
	ldr q17, [x27, #848]
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v16.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	cmeq v18.2d, v19.2d, v24.2d
	add x17, x11, x14
	mul x24, x16, x17
	add v19.2d, v19.2d, v20.2d
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #864]
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	bit v0.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x27, #880]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v1.16b, v17.16b, v18.16b
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr q17, [x27, #896]
	adds x22, x22, x25
	adc x23, x23, x26
	bit v2.16b, v17.16b, v18.16b
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	ldr q17, [x27, #912]
	str x16, [x0, #1192]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	bit v3.16b, v17.16b, v18.16b
	add x16, x8, x9
	add x17, x20, x21
	ldr q17, [x27, #928]
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v4.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	ldr q17, [x27, #944]
	lsl x22, x22, #1
	add x16, x1, x7
	bit v5.16b, v17.16b, v18.16b
	add x17, x10, x19
	mul x24, x16, x17
	ldr q17, [x27, #960]
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	bit v6.16b, v17.16b, v18.16b
	add x16, x2, x6
	add x17, x11, x15
	ldr q17, [x27, #976]
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v7.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	ldr q17, [x27, #992]
	add x17, x12, x14
	mul x24, x16, x17
	bit v16.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	cmeq v18.2d, v19.2d, v24.2d
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	add v19.2d, v19.2d, v20.2d
	sbc x23, x23, x17
	adds x22, x22, x25
	ldr q17, [x27, #1008]
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	bit v0.16b, v17.16b, v18.16b
	extr x25, x23, x22, #58
	str x16, [x0, #1200]
	lsr x26, x23, #58
	ldr q17, [x27, #1024]
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	bit v1.16b, v17.16b, v18.16b
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	ldr q17, [x27, #1040]
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	bit v2.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x27, #1056]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v3.16b, v17.16b, v18.16b
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	ldr q17, [x27, #1072]
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v4.16b, v17.16b, v18.16b
	adc x23, x23, x17
	add x16, x3, x6
	ldr q17, [x27, #1088]
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v5.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q17, [x27, #1104]
	add x16, x4, x5
	add x17, x13, x14
	bit v6.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #1120]
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	bit v7.16b, v17.16b, v18.16b
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr q17, [x27, #1136]
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	bit v16.16b, v17.16b, v18.16b
	extr x25, x23, x22, #58
	str x16, [x0, #1208]
	cmeq v18.2d, v19.2d, v24.2d
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	add v19.2d, v19.2d, v20.2d
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	ldr q17, [x27, #1152]
	add x17, x10, x21
	mul x24, x16, x17
	bit v0.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x27, #1168]
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	bit v1.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x27, #1184]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v2.16b, v17.16b, v18.16b
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	ldr q17, [x27, #1200]
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v3.16b, v17.16b, v18.16b
	adc x23, x23, x17
	add x16, x4, x6
	ldr q17, [x27, #1216]
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v4.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q17, [x27, #1232]
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	bit v5.16b, v17.16b, v18.16b
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	ldr q17, [x27, #1248]
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	bit v6.16b, v17.16b, v18.16b
	str x16, [x0, #1216]
	lsr x26, x23, #58
	ldr q17, [x27, #1264]
	ldr x16, [x0, #1152]
	ldr x17, [x0, #1160]
	extr x26, x26, x25, #57
	bit v7.16b, v17.16b, v18.16b
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	ldr q17, [x27, #1280]
	add x16, x16, x25
	add x17, x17, x26
	bit v16.16b, v17.16b, v18.16b
	str x16, [x0, #1152]
	str x17, [x0, #1160]
	add x27, x27, #1296
	mov v29.d[1], x27
	umov x27, v29.d[0]
	add x24, x0, #1152
	ldp x16, x17, [x24, #0]
	stp x16, x17, [x27, #0]
	ldp x16, x17, [x24, #16]
	stp x16, x17, [x27, #16]
	ldp x16, x17, [x24, #32]
	stp x16, x17, [x27, #32]
	ldp x16, x17, [x24, #48]
	stp x16, x17, [x27, #48]
	ldr x16, [x24, #64]
	str x16, [x27, #64]
	ret
	.p2align 6

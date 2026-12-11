// The functions of `src/internal/vg_p521_mul58_select.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul58_select:
	mov v29.d[0], x30
	umov x30, v29.d[1]
	mul x25, x1, x10
	cmeq v18.2d, v19.2d, v24.2d
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	add v19.2d, v19.2d, v20.2d
	mul x16, x2, x11
	umulh x17, x2, x11
	ldr q17, [x30, #0]
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	bit v0.16b, v17.16b, v18.16b
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	ldr q17, [x30, #16]
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	bit v1.16b, v17.16b, v18.16b
	adc x26, x26, x17
	mul x16, x4, x13
	ldr q17, [x30, #32]
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	bit v2.16b, v17.16b, v18.16b
	adc x26, x26, x17
	mul x16, x5, x14
	ldr q17, [x30, #48]
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	bit v3.16b, v17.16b, v18.16b
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	ldr q17, [x30, #64]
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	bit v4.16b, v17.16b, v18.16b
	adds x25, x25, x16
	adc x26, x26, x17
	ldr q17, [x30, #80]
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	bit v5.16b, v17.16b, v18.16b
	adds x25, x25, x16
	adc x26, x26, x17
	ldr q17, [x30, #96]
	mul x16, x8, x20
	umulh x17, x8, x20
	bit v6.16b, v17.16b, v18.16b
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	ldr q17, [x30, #112]
	mul x16, x9, x21
	umulh x17, x9, x21
	bit v7.16b, v17.16b, v18.16b
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	ldr q17, [x30, #128]
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	bit v16.16b, v17.16b, v18.16b
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	cmeq v18.2d, v19.2d, v24.2d
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	add v19.2d, v19.2d, v20.2d
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	ldr q17, [x30, #144]
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	bit v0.16b, v17.16b, v18.16b
	subs x25, x25, x16
	sbc x26, x26, x17
	ldr q17, [x30, #160]
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	bit v1.16b, v17.16b, v18.16b
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldr q17, [x30, #176]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	bit v2.16b, v17.16b, v18.16b
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	ldr q17, [x30, #192]
	subs x25, x25, x16
	sbc x26, x26, x17
	bit v3.16b, v17.16b, v18.16b
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	ldr q17, [x30, #208]
	subs x25, x25, x16
	sbc x26, x26, x17
	bit v4.16b, v17.16b, v18.16b
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	ldr q17, [x30, #224]
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	bit v5.16b, v17.16b, v18.16b
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	ldr q17, [x30, #240]
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	bit v6.16b, v17.16b, v18.16b
	add x16, x2, x9
	add x17, x11, x21
	ldr q17, [x30, #256]
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v7.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	ldr q17, [x30, #272]
	add x17, x12, x20
	mul x24, x16, x17
	bit v16.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	cmeq v18.2d, v19.2d, v24.2d
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	add v19.2d, v19.2d, v20.2d
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x30, #288]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v0.16b, v17.16b, v18.16b
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	ldr q17, [x30, #304]
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v1.16b, v17.16b, v18.16b
	adc x23, x23, x17
	extr x23, x23, x22, #63
	ldr q17, [x30, #320]
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	bit v2.16b, v17.16b, v18.16b
	sbc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	ldr q17, [x30, #336]
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	bit v3.16b, v17.16b, v18.16b
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	ldr q17, [x30, #352]
	lsl x22, x22, #1
	add x16, x3, x9
	bit v4.16b, v17.16b, v18.16b
	add x17, x12, x21
	mul x24, x16, x17
	ldr q17, [x30, #368]
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	bit v5.16b, v17.16b, v18.16b
	add x16, x4, x8
	add x17, x13, x20
	ldr q17, [x30, #384]
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v6.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	ldr q17, [x30, #400]
	add x17, x14, x19
	mul x24, x16, x17
	bit v7.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x30, #416]
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	bit v16.16b, v17.16b, v18.16b
	add x16, x1, x2
	add x17, x10, x11
	cmeq v18.2d, v19.2d, v24.2d
	mul x24, x16, x17
	umulh x17, x16, x17
	add v19.2d, v19.2d, v20.2d
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q17, [x30, #432]
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	bit v0.16b, v17.16b, v18.16b
	adds x22, x22, x25
	adc x23, x23, x26
	ldr q17, [x30, #448]
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	bit v1.16b, v17.16b, v18.16b
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	ldr q17, [x30, #464]
	add x16, x4, x9
	add x17, x13, x21
	bit v2.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x30, #480]
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	bit v3.16b, v17.16b, v18.16b
	add x17, x14, x20
	mul x24, x16, x17
	ldr q17, [x30, #496]
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v4.16b, v17.16b, v18.16b
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	ldr q17, [x30, #512]
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v5.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q17, [x30, #528]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	bit v6.16b, v17.16b, v18.16b
	add x17, x10, x12
	mul x24, x16, x17
	ldr q17, [x30, #544]
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v7.16b, v17.16b, v18.16b
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	ldr q17, [x30, #560]
	sbc x23, x23, x17
	adds x22, x22, x25
	bit v16.16b, v17.16b, v18.16b
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	cmeq v18.2d, v19.2d, v24.2d
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	add v19.2d, v19.2d, v20.2d
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	ldr q17, [x30, #576]
	lsl x22, x22, #1
	add x16, x5, x9
	bit v0.16b, v17.16b, v18.16b
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x30, #592]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v1.16b, v17.16b, v18.16b
	add x16, x6, x8
	add x17, x15, x20
	ldr q17, [x30, #608]
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v2.16b, v17.16b, v18.16b
	adc x23, x23, x17
	extr x23, x23, x22, #63
	ldr q17, [x30, #624]
	lsl x22, x22, #1
	add x16, x1, x4
	bit v3.16b, v17.16b, v18.16b
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x30, #640]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v4.16b, v17.16b, v18.16b
	add x16, x2, x3
	add x17, x11, x12
	ldr q17, [x30, #656]
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v5.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	ldr q17, [x30, #672]
	subs x22, x22, x16
	sbc x23, x23, x17
	bit v6.16b, v17.16b, v18.16b
	adds x22, x22, x25
	adc x23, x23, x26
	ldr q17, [x30, #688]
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	bit v7.16b, v17.16b, v18.16b
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	ldr q17, [x30, #704]
	add x16, x6, x9
	add x17, x15, x21
	bit v16.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	cmeq v18.2d, v19.2d, v24.2d
	adc x23, x23, x17
	add x16, x7, x8
	add v19.2d, v19.2d, v20.2d
	add x17, x19, x20
	mul x24, x16, x17
	ldr q17, [x30, #720]
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	bit v0.16b, v17.16b, v18.16b
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldr q17, [x30, #736]
	add x16, x1, x5
	add x17, x10, x14
	bit v1.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x30, #752]
	adc x23, x23, x17
	add x16, x2, x4
	bit v2.16b, v17.16b, v18.16b
	add x17, x11, x13
	mul x24, x16, x17
	ldr q17, [x30, #768]
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	bit v3.16b, v17.16b, v18.16b
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	ldr q17, [x30, #784]
	sbc x23, x23, x17
	adds x22, x22, x25
	bit v4.16b, v17.16b, v18.16b
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	ldr q17, [x30, #800]
	str x16, [x27, #32]
	lsr x26, x23, #58
	bit v5.16b, v17.16b, v18.16b
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	ldr q17, [x30, #816]
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	bit v6.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x30, #832]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v7.16b, v17.16b, v18.16b
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	ldr q17, [x30, #848]
	add x17, x10, x15
	mul x24, x16, x17
	bit v16.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	cmeq v18.2d, v19.2d, v24.2d
	adc x23, x23, x17
	add x16, x2, x5
	add v19.2d, v19.2d, v20.2d
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x30, #864]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v0.16b, v17.16b, v18.16b
	add x16, x3, x4
	add x17, x12, x13
	ldr q17, [x30, #880]
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v1.16b, v17.16b, v18.16b
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	ldr q17, [x30, #896]
	subs x22, x22, x16
	sbc x23, x23, x17
	bit v2.16b, v17.16b, v18.16b
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	ldr q17, [x30, #912]
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	bit v3.16b, v17.16b, v18.16b
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	ldr q17, [x30, #928]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	bit v4.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x30, #944]
	adc x23, x23, x17
	extr x23, x23, x22, #63
	bit v5.16b, v17.16b, v18.16b
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	ldr q17, [x30, #960]
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v6.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q17, [x30, #976]
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	bit v7.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x30, #992]
	adc x23, x23, x17
	add x16, x3, x5
	bit v16.16b, v17.16b, v18.16b
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	cmeq v18.2d, v19.2d, v24.2d
	adds x22, x22, x24
	adc x23, x23, x17
	add v19.2d, v19.2d, v20.2d
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	ldr q17, [x30, #1008]
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	bit v0.16b, v17.16b, v18.16b
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	ldr q17, [x30, #1024]
	str x16, [x27, #48]
	lsr x26, x23, #58
	bit v1.16b, v17.16b, v18.16b
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldr q17, [x30, #1040]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	bit v2.16b, v17.16b, v18.16b
	add x16, x1, x8
	add x17, x10, x20
	ldr q17, [x30, #1056]
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v3.16b, v17.16b, v18.16b
	adc x23, x23, x17
	add x16, x2, x7
	ldr q17, [x30, #1072]
	add x17, x11, x19
	mul x24, x16, x17
	bit v4.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x30, #1088]
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	bit v5.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x30, #1104]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v6.16b, v17.16b, v18.16b
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	ldr q17, [x30, #1120]
	umulh x17, x16, x17
	adds x22, x22, x24
	bit v7.16b, v17.16b, v18.16b
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	ldr q17, [x30, #1136]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	bit v16.16b, v17.16b, v18.16b
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	cmeq v18.2d, v19.2d, v24.2d
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	add v19.2d, v19.2d, v20.2d
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	ldr q17, [x30, #1152]
	lsl x22, x22, #1
	add x16, x1, x9
	bit v0.16b, v17.16b, v18.16b
	add x17, x10, x21
	mul x24, x16, x17
	ldr q17, [x30, #1168]
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	bit v1.16b, v17.16b, v18.16b
	add x16, x2, x8
	add x17, x11, x20
	ldr q17, [x30, #1184]
	mul x24, x16, x17
	umulh x17, x16, x17
	bit v2.16b, v17.16b, v18.16b
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	ldr q17, [x30, #1200]
	add x17, x12, x19
	mul x24, x16, x17
	bit v3.16b, v17.16b, v18.16b
	umulh x17, x16, x17
	adds x22, x22, x24
	ldr q17, [x30, #1216]
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	bit v4.16b, v17.16b, v18.16b
	mul x24, x16, x17
	umulh x17, x16, x17
	ldr q17, [x30, #1232]
	adds x22, x22, x24
	adc x23, x23, x17
	bit v5.16b, v17.16b, v18.16b
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr q17, [x30, #1248]
	adds x22, x22, x25
	adc x23, x23, x26
	bit v6.16b, v17.16b, v18.16b
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	ldr q17, [x30, #1264]
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	bit v7.16b, v17.16b, v18.16b
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	ldr q17, [x30, #1280]
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	bit v16.16b, v17.16b, v18.16b
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x30, x30, #1296
	mov v29.d[1], x30
	umov x30, v29.d[0]
	ret
	.p2align 6

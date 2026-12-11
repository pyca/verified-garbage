// The functions of `src/internal/vg_p521_comb_point.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb_point:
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
	mov v29.d[0], x30
	umov x30, v29.d[1]
	movz x17, #7, lsl #0
20:
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x30, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x30, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x30, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x30, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x30, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x30, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x30, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x30, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x30, #128]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x30, #144]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x30, #160]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x30, #176]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x30, #192]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x30, #208]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x30, #224]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x30, #240]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x30, #256]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x30, #272]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x30, #288]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x30, #304]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x30, #320]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x30, #336]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x30, #352]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x30, #368]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x30, #384]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x30, #400]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x30, #416]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x30, #432]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x30, #448]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x30, #464]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x30, #480]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x30, #496]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x30, #512]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x30, #528]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x30, #544]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x30, #560]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x30, #576]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x30, #592]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x30, #608]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x30, #624]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x30, #640]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x30, #656]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x30, #672]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x30, #688]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x30, #704]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x30, #720]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x30, #736]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x30, #752]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x30, #768]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x30, #784]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x30, #800]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x30, #816]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x30, #832]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x30, #848]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x30, #864]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x30, #880]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x30, #896]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x30, #912]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x30, #928]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x30, #944]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x30, #960]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x30, #976]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x30, #992]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x30, #1008]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x30, #1024]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x30, #1040]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x30, #1056]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x30, #1072]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x30, #1088]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x30, #1104]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x30, #1120]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x30, #1136]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x30, #1152]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x30, #1168]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x30, #1184]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x30, #1200]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x30, #1216]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x30, #1232]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x30, #1248]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x30, #1264]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x30, #1280]
	bit v16.16b, v17.16b, v18.16b
	add x30, x30, #1296
	sub x17, x17, #1
	cbnz x17, 20b
	umov x30, v29.d[0]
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
	ret
	.p2align 6

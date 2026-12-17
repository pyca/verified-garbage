// The functions of `src/internal/vg_p521_comb_point.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb_point:
	umov x17, v30.d[0]
	lsl x10, x17, #3
	sub x10, x0, x10
	add x10, x10, #2808
	ldr x10, [x10, #0]
	and x11, x10, #0x3f
	and x10, x10, #0xff
	str x10, [x0, #1520]
	movz x16, #76, lsl #0
	sub x16, x16, x17
	movz x1, #137, lsl #0
	mul x1, x16, x1
	lsr x1, x1, #11
	movz x17, #15, lsl #0
	mul x17, x1, x17
	sub x16, x16, x17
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
	movz x17, #7, lsl #0
20:
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #144]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #160]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #176]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #192]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #208]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #224]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #240]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #256]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #272]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #288]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #304]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #320]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #336]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #352]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #368]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #384]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #400]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #416]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #432]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #448]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #464]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #480]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #496]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #512]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #528]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #544]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #560]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #576]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #592]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #608]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #624]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #640]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #656]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #672]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #688]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #704]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #720]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #736]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #752]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #768]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #784]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #800]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #816]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #832]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #848]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #864]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #880]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #896]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #912]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #928]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #944]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #960]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #976]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #992]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #1008]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #1024]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #1040]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #1056]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #1072]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #1088]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #1104]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #1120]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #1136]
	bit v16.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #1152]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #1168]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #1184]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #1200]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #1216]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #1232]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #1248]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #1264]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #1280]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #1296
	sub x17, x17, #1
	cbnz x17, 20b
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

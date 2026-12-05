// The functions of `src/internal/vg_p384_comb_point.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb_point:
	add x26, x0, #672
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	ldr x6, [x0, #720]
	movz x2, #255, lsl #0
	and x3, x17, x2
	str x3, [x0, #768]
	extr x17, x22, x17, #7
	extr x22, x23, x22, #7
	extr x23, x11, x23, #7
	extr x11, x12, x11, #7
	extr x12, x13, x12, #7
	extr x13, x6, x13, #7
	lsr x6, x6, #7
	str x6, [x0, #720]
	add x28, x0, #672
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	lsr x2, x3, #7
	movz x1, #0, lsl #0
	sub x2, x1, x2
	eor x1, x3, x2
	movz x2, #255, lsl #0
	and x1, x1, x2
	add x1, x1, #1
	lsr x1, x1, #1
	sub x1, x1, #1
	umov x16, v30.d[0]
	sub x2, x16, #2
	lsr x2, x2, #63
	add x16, x16, x2
	movz x2, #56, lsl #0
	sub x16, x2, x16
	movz x2, #6144, lsl #0
	mul x16, x16, x2
	adrp x2, {VG_P384_COMB}
	add x2, x2, {VG_P384_COMB}
	add x16, x16, x2
	movz x2, #1, lsl #0
	dup v24.2d, x1
	dup v20.2d, x2
	movi v19.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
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
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #96]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #144]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #160]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #176]
	bit v5.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #192]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #208]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #224]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #240]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #256]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #272]
	bit v5.16b, v17.16b, v18.16b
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
	add x16, x16, #384
	mov v29.d[1], x16
	movz x2, #6, lsl #0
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
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #96]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #144]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #160]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #176]
	bit v5.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #192]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #208]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #224]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #240]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #256]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #272]
	bit v5.16b, v17.16b, v18.16b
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
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #384]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #400]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #416]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #432]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #448]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #464]
	bit v5.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #480]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #496]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #512]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #528]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #544]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #560]
	bit v5.16b, v17.16b, v18.16b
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
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #672]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #688]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #704]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #720]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #736]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #752]
	bit v5.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #768]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #784]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #800]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #816]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #832]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #848]
	bit v5.16b, v17.16b, v18.16b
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
	add x16, x16, #960
	sub x2, x2, #1
	cbnz x2, 20b
	add x16, x0, #480
	str q0, [x16, #0]
	str q1, [x16, #16]
	str q2, [x16, #32]
	str q3, [x16, #48]
	str q4, [x16, #64]
	str q5, [x16, #80]
	ldr x3, [x0, #768]
	lsr x3, x3, #7
	add x26, x0, #528
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x3, x3, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x28, x0, #528
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6

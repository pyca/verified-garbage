// The functions of `src/internal/vg_mldsa_rej_ntt_poly2_absorb_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_ntt_poly2_absorb_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x2, #7968]
	str x20, [x2, #7976]
	str x21, [x2, #7984]
	str x22, [x2, #7992]
	str x23, [x2, #8000]
	str x24, [x2, #8008]
	str x25, [x2, #8016]
	str x26, [x2, #8024]
	str x27, [x2, #8032]
	umov x8, v8.d[0]
	str x8, [x2, #8048]
	umov x8, v9.d[0]
	str x8, [x2, #8056]
	umov x8, v10.d[0]
	str x8, [x2, #8064]
	umov x8, v11.d[0]
	str x8, [x2, #8072]
	umov x8, v12.d[0]
	str x8, [x2, #8080]
	umov x8, v13.d[0]
	str x8, [x2, #8088]
	umov x8, v14.d[0]
	str x8, [x2, #8096]
	umov x8, v15.d[0]
	str x8, [x2, #8104]
	add x19, x2, #0
	add x20, x0, #0
	add x21, x1, #0
	add x23, x3, #0
	add x22, x4, #0
	movz x27, #5, lsl #0
	sub x27, x27, x4
	movi v0.2d, #0
	str q0, [x19, #0]
	str q0, [x19, #16]
	str q0, [x19, #32]
	str q0, [x19, #48]
	str q0, [x19, #64]
	str q0, [x19, #80]
	str q0, [x19, #96]
	str q0, [x19, #112]
	str q0, [x19, #128]
	str q0, [x19, #144]
	str q0, [x19, #160]
	str q0, [x19, #176]
	str q0, [x19, #192]
	str q0, [x19, #208]
	str q0, [x19, #224]
	str q0, [x19, #240]
	str q0, [x19, #256]
	str q0, [x19, #272]
	str q0, [x19, #288]
	str q0, [x19, #304]
	str q0, [x19, #320]
	str q0, [x19, #336]
	str q0, [x19, #352]
	str q0, [x19, #368]
	str q0, [x19, #384]
	str q0, [x19, #400]
	str q0, [x19, #416]
	str q0, [x19, #432]
	str q0, [x19, #448]
	str q0, [x19, #464]
	str q0, [x19, #480]
	str q0, [x19, #496]
	str q0, [x19, #512]
	str q0, [x19, #528]
	str q0, [x19, #544]
	str q0, [x19, #560]
	str q0, [x19, #576]
	str q0, [x19, #592]
	str q0, [x19, #608]
	str q0, [x19, #624]
	str q0, [x19, #640]
	str q0, [x19, #656]
	str q0, [x19, #672]
	str q0, [x19, #688]
	str q0, [x19, #704]
	str q0, [x19, #720]
	str q0, [x19, #736]
	str q0, [x19, #752]
	str q0, [x19, #768]
	str q0, [x19, #784]
	add x2, x19, #0
	add x3, x20, #0
	add x4, x3, #34
	ldr x6, [x3, #0]
	ldr x7, [x4, #0]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #0]
	ldr x6, [x3, #8]
	ldr x7, [x4, #8]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #16]
	ldr x6, [x3, #16]
	ldr x7, [x4, #16]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #32]
	ldr x6, [x3, #24]
	ldr x7, [x4, #24]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #48]
	ldrb w6, [x3, #32]
	ldrb w8, [x3, #33]
	lsl x8, x8, #8
	add x6, x6, x8
	ldrb w7, [x4, #32]
	ldrb w8, [x4, #33]
	lsl x8, x8, #8
	add x7, x7, x8
	movz x9, #31, lsl #16
	add x6, x6, x9
	add x7, x7, x9
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #64]
	movz x9, #32768, lsl #48
	dup v0.2d, x9
	str q0, [x2, #320]
	movz x4, #256, lsl #0
	str x4, [x19, #7904]
	str x4, [x19, #7912]
	add x4, x19, #4016
	add x5, x19, #400
	ldp x6, x7, [x4, #0]
	stp x6, x7, [x5, #0]
	ldp x6, x7, [x4, #16]
	stp x6, x7, [x5, #16]
	ldp x6, x7, [x4, #32]
	stp x6, x7, [x5, #32]
	ldp x6, x7, [x4, #48]
	stp x6, x7, [x5, #48]
	ldp x6, x7, [x4, #64]
	stp x6, x7, [x5, #64]
	ldp x6, x7, [x4, #80]
	stp x6, x7, [x5, #80]
	ldp x6, x7, [x4, #96]
	stp x6, x7, [x5, #96]
	ldp x6, x7, [x4, #112]
	stp x6, x7, [x5, #112]
	ldp x6, x7, [x4, #128]
	stp x6, x7, [x5, #128]
	ldp x6, x7, [x4, #144]
	stp x6, x7, [x5, #144]
	ldp x6, x7, [x4, #160]
	stp x6, x7, [x5, #160]
	ldp x6, x7, [x4, #176]
	stp x6, x7, [x5, #176]
	ldr x6, [x4, #192]
	str x6, [x5, #192]
	add x24, x19, #840
20:
	add x5, x19, #400
	ldp x6, x7, [x23, #0]
	ldp x8, x9, [x5, #0]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #0]
	ldp x6, x7, [x23, #16]
	ldp x8, x9, [x5, #16]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #16]
	ldp x6, x7, [x23, #32]
	ldp x8, x9, [x5, #32]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #32]
	ldp x6, x7, [x23, #48]
	ldp x8, x9, [x5, #48]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #48]
	ldp x6, x7, [x23, #64]
	ldp x8, x9, [x5, #64]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #64]
	ldp x6, x7, [x23, #80]
	ldp x8, x9, [x5, #80]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #80]
	ldp x6, x7, [x23, #96]
	ldp x8, x9, [x5, #96]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #96]
	ldp x6, x7, [x23, #112]
	ldp x8, x9, [x5, #112]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #112]
	ldr x6, [x23, #128]
	ldr x8, [x5, #128]
	eor x6, x6, x8
	str x6, [x5, #128]
	add x23, x23, #136
	add x2, x19, #3872
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x19, #400
	bl {vg_keccak_f1600_x3_sha3}
	ldr x30, [x19, #4000]
	ldr q0, [x19, #0]
	ldr q1, [x19, #16]
	ldr q2, [x19, #32]
	ldr q3, [x19, #48]
	ldr q4, [x19, #64]
	ldr q5, [x19, #80]
	ldr q6, [x19, #96]
	ldr q7, [x19, #112]
	ldr q8, [x19, #128]
	ldr q9, [x19, #144]
	ldr q10, [x19, #160]
	ldr q11, [x19, #176]
	ldr q12, [x19, #192]
	ldr q13, [x19, #208]
	ldr q14, [x19, #224]
	ldr q15, [x19, #240]
	ldr q16, [x19, #256]
	ldr q17, [x19, #272]
	ldr q18, [x19, #288]
	ldr q19, [x19, #304]
	ldr q20, [x19, #320]
	ldr q21, [x19, #336]
	ldr q22, [x19, #352]
	ldr q23, [x19, #368]
	ldr q24, [x19, #384]
	add x25, x24, #1008
	trn1 v26.2d, v0.2d, v1.2d
	trn2 v27.2d, v0.2d, v1.2d
	str q26, [x24, #0]
	str q27, [x25, #0]
	trn1 v26.2d, v2.2d, v3.2d
	trn2 v27.2d, v2.2d, v3.2d
	str q26, [x24, #16]
	str q27, [x25, #16]
	trn1 v26.2d, v4.2d, v5.2d
	trn2 v27.2d, v4.2d, v5.2d
	str q26, [x24, #32]
	str q27, [x25, #32]
	trn1 v26.2d, v6.2d, v7.2d
	trn2 v27.2d, v6.2d, v7.2d
	str q26, [x24, #48]
	str q27, [x25, #48]
	trn1 v26.2d, v8.2d, v9.2d
	trn2 v27.2d, v8.2d, v9.2d
	str q26, [x24, #64]
	str q27, [x25, #64]
	trn1 v26.2d, v10.2d, v11.2d
	trn2 v27.2d, v10.2d, v11.2d
	str q26, [x24, #80]
	str q27, [x25, #80]
	trn1 v26.2d, v12.2d, v13.2d
	trn2 v27.2d, v12.2d, v13.2d
	str q26, [x24, #96]
	str q27, [x25, #96]
	trn1 v26.2d, v14.2d, v15.2d
	trn2 v27.2d, v14.2d, v15.2d
	str q26, [x24, #112]
	str q27, [x25, #112]
	trn1 v26.2d, v16.2d, v17.2d
	trn2 v27.2d, v16.2d, v17.2d
	str q26, [x24, #128]
	str q27, [x25, #128]
	trn1 v26.2d, v18.2d, v19.2d
	trn2 v27.2d, v18.2d, v19.2d
	str q26, [x24, #144]
	str q27, [x25, #144]
	umov x6, v20.d[0]
	umov x7, v20.d[1]
	str x6, [x24, #160]
	str x7, [x25, #160]
	add x24, x24, #168
	sub x22, x22, #1
	cbnz x22, 20b
	add x4, x19, #400
	add x5, x19, #4016
	ldp x6, x7, [x4, #0]
	stp x6, x7, [x5, #0]
	ldp x6, x7, [x4, #16]
	stp x6, x7, [x5, #16]
	ldp x6, x7, [x4, #32]
	stp x6, x7, [x5, #32]
	ldp x6, x7, [x4, #48]
	stp x6, x7, [x5, #48]
	ldp x6, x7, [x4, #64]
	stp x6, x7, [x5, #64]
	ldp x6, x7, [x4, #80]
	stp x6, x7, [x5, #80]
	ldp x6, x7, [x4, #96]
	stp x6, x7, [x5, #96]
	ldp x6, x7, [x4, #112]
	stp x6, x7, [x5, #112]
	ldp x6, x7, [x4, #128]
	stp x6, x7, [x5, #128]
	ldp x6, x7, [x4, #144]
	stp x6, x7, [x5, #144]
	ldp x6, x7, [x4, #160]
	stp x6, x7, [x5, #160]
	ldp x6, x7, [x4, #176]
	stp x6, x7, [x5, #176]
	ldr x6, [x4, #192]
	str x6, [x5, #192]
	add x22, x27, #0
	cbz x22, 21f
22:
	add x2, x19, #3872
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x19, #400
	bl {vg_keccak_f1600_x3_sha3}
	ldr x30, [x19, #4000]
	ldr q0, [x19, #0]
	ldr q1, [x19, #16]
	ldr q2, [x19, #32]
	ldr q3, [x19, #48]
	ldr q4, [x19, #64]
	ldr q5, [x19, #80]
	ldr q6, [x19, #96]
	ldr q7, [x19, #112]
	ldr q8, [x19, #128]
	ldr q9, [x19, #144]
	ldr q10, [x19, #160]
	ldr q11, [x19, #176]
	ldr q12, [x19, #192]
	ldr q13, [x19, #208]
	ldr q14, [x19, #224]
	ldr q15, [x19, #240]
	ldr q16, [x19, #256]
	ldr q17, [x19, #272]
	ldr q18, [x19, #288]
	ldr q19, [x19, #304]
	ldr q20, [x19, #320]
	ldr q21, [x19, #336]
	ldr q22, [x19, #352]
	ldr q23, [x19, #368]
	ldr q24, [x19, #384]
	add x25, x24, #1008
	trn1 v26.2d, v0.2d, v1.2d
	trn2 v27.2d, v0.2d, v1.2d
	str q26, [x24, #0]
	str q27, [x25, #0]
	trn1 v26.2d, v2.2d, v3.2d
	trn2 v27.2d, v2.2d, v3.2d
	str q26, [x24, #16]
	str q27, [x25, #16]
	trn1 v26.2d, v4.2d, v5.2d
	trn2 v27.2d, v4.2d, v5.2d
	str q26, [x24, #32]
	str q27, [x25, #32]
	trn1 v26.2d, v6.2d, v7.2d
	trn2 v27.2d, v6.2d, v7.2d
	str q26, [x24, #48]
	str q27, [x25, #48]
	trn1 v26.2d, v8.2d, v9.2d
	trn2 v27.2d, v8.2d, v9.2d
	str q26, [x24, #64]
	str q27, [x25, #64]
	trn1 v26.2d, v10.2d, v11.2d
	trn2 v27.2d, v10.2d, v11.2d
	str q26, [x24, #80]
	str q27, [x25, #80]
	trn1 v26.2d, v12.2d, v13.2d
	trn2 v27.2d, v12.2d, v13.2d
	str q26, [x24, #96]
	str q27, [x25, #96]
	trn1 v26.2d, v14.2d, v15.2d
	trn2 v27.2d, v14.2d, v15.2d
	str q26, [x24, #112]
	str q27, [x25, #112]
	trn1 v26.2d, v16.2d, v17.2d
	trn2 v27.2d, v16.2d, v17.2d
	str q26, [x24, #128]
	str q27, [x25, #128]
	trn1 v26.2d, v18.2d, v19.2d
	trn2 v27.2d, v18.2d, v19.2d
	str q26, [x24, #144]
	str q27, [x25, #144]
	umov x6, v20.d[0]
	umov x7, v20.d[1]
	str x6, [x24, #160]
	str x7, [x25, #160]
	add x24, x24, #168
	sub x22, x22, #1
	cbnz x22, 22b
21:
	add x24, x19, #840
	add x25, x21, #0
	add x26, x19, #3952
	add x26, x26, #3952
	movz x27, #2, lsl #0
23:
	add x2, x24, #0
	add x3, x25, #0
	ldr x4, [x26, #0]
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	movz x5, #280, lsl #0
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	movz x10, #127, lsl #0
	add x1, x30, #0
	bl {vg_mldsa_rej_ntt_parse}
	add x30, x1, #0
	str x4, [x26, #0]
	add x24, x24, #1008
	add x25, x25, #1024
	add x26, x26, #8
	sub x27, x27, #1
	cbnz x27, 23b
	ldr x27, [x19, #7904]
	ldr x6, [x19, #7912]
	orr x27, x27, x6
	cbz x27, 24f
	add x24, x19, #1680
	movz x22, #1, lsl #0
	add x2, x19, #3872
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x19, #400
	bl {vg_keccak_f1600_x3_sha3}
	ldr x30, [x19, #4000]
	ldr q0, [x19, #0]
	ldr q1, [x19, #16]
	ldr q2, [x19, #32]
	ldr q3, [x19, #48]
	ldr q4, [x19, #64]
	ldr q5, [x19, #80]
	ldr q6, [x19, #96]
	ldr q7, [x19, #112]
	ldr q8, [x19, #128]
	ldr q9, [x19, #144]
	ldr q10, [x19, #160]
	ldr q11, [x19, #176]
	ldr q12, [x19, #192]
	ldr q13, [x19, #208]
	ldr q14, [x19, #224]
	ldr q15, [x19, #240]
	ldr q16, [x19, #256]
	ldr q17, [x19, #272]
	ldr q18, [x19, #288]
	ldr q19, [x19, #304]
	ldr q20, [x19, #320]
	ldr q21, [x19, #336]
	ldr q22, [x19, #352]
	ldr q23, [x19, #368]
	ldr q24, [x19, #384]
	add x25, x24, #1008
	trn1 v26.2d, v0.2d, v1.2d
	trn2 v27.2d, v0.2d, v1.2d
	str q26, [x24, #0]
	str q27, [x25, #0]
	trn1 v26.2d, v2.2d, v3.2d
	trn2 v27.2d, v2.2d, v3.2d
	str q26, [x24, #16]
	str q27, [x25, #16]
	trn1 v26.2d, v4.2d, v5.2d
	trn2 v27.2d, v4.2d, v5.2d
	str q26, [x24, #32]
	str q27, [x25, #32]
	trn1 v26.2d, v6.2d, v7.2d
	trn2 v27.2d, v6.2d, v7.2d
	str q26, [x24, #48]
	str q27, [x25, #48]
	trn1 v26.2d, v8.2d, v9.2d
	trn2 v27.2d, v8.2d, v9.2d
	str q26, [x24, #64]
	str q27, [x25, #64]
	trn1 v26.2d, v10.2d, v11.2d
	trn2 v27.2d, v10.2d, v11.2d
	str q26, [x24, #80]
	str q27, [x25, #80]
	trn1 v26.2d, v12.2d, v13.2d
	trn2 v27.2d, v12.2d, v13.2d
	str q26, [x24, #96]
	str q27, [x25, #96]
	trn1 v26.2d, v14.2d, v15.2d
	trn2 v27.2d, v14.2d, v15.2d
	str q26, [x24, #112]
	str q27, [x25, #112]
	trn1 v26.2d, v16.2d, v17.2d
	trn2 v27.2d, v16.2d, v17.2d
	str q26, [x24, #128]
	str q27, [x25, #128]
	trn1 v26.2d, v18.2d, v19.2d
	trn2 v27.2d, v18.2d, v19.2d
	str q26, [x24, #144]
	str q27, [x25, #144]
	umov x6, v20.d[0]
	umov x7, v20.d[1]
	str x6, [x24, #160]
	str x7, [x25, #160]
	add x24, x24, #168
	sub x22, x22, #1
	add x24, x19, #1680
	add x25, x21, #0
	add x26, x19, #3952
	add x26, x26, #3952
	movz x27, #2, lsl #0
25:
	add x2, x24, #0
	add x3, x25, #0
	ldr x4, [x26, #0]
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	movz x5, #56, lsl #0
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	movz x10, #127, lsl #0
	add x1, x30, #0
	bl {vg_mldsa_rej_ntt_parse}
	add x30, x1, #0
	str x4, [x26, #0]
	add x24, x24, #1008
	add x25, x25, #1024
	add x26, x26, #8
	sub x27, x27, #1
	cbnz x27, 25b
	ldr x27, [x19, #7904]
	ldr x6, [x19, #7912]
	orr x27, x27, x6
24:
	sub x27, x27, #1
	lsr x27, x27, #63
	add x0, x27, #0
	ldr x8, [x19, #8048]
	mov v8.d[0], x8
	ldr x8, [x19, #8056]
	mov v9.d[0], x8
	ldr x8, [x19, #8064]
	mov v10.d[0], x8
	ldr x8, [x19, #8072]
	mov v11.d[0], x8
	ldr x8, [x19, #8080]
	mov v12.d[0], x8
	ldr x8, [x19, #8088]
	mov v13.d[0], x8
	ldr x8, [x19, #8096]
	mov v14.d[0], x8
	ldr x8, [x19, #8104]
	mov v15.d[0], x8
	ldr x20, [x19, #7976]
	ldr x21, [x19, #7984]
	ldr x22, [x19, #7992]
	ldr x23, [x19, #8000]
	ldr x24, [x19, #8008]
	ldr x25, [x19, #8016]
	ldr x26, [x19, #8024]
	ldr x27, [x19, #8032]
	ldr x19, [x19, #7968]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

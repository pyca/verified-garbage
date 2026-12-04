.text






.globl vg_keccak_f1600_x2_sha3
.globl _vg_keccak_f1600_x2_sha3
.p2align 6
vg_keccak_f1600_x2_sha3:
_vg_keccak_f1600_x2_sha3:
	str q8, [x1, #0]
	str q9, [x1, #16]
	str q10, [x1, #32]
	str q11, [x1, #48]
	str q12, [x1, #64]
	str q13, [x1, #80]
	str q14, [x1, #96]
	str q15, [x1, #112]
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	ldr q2, [x0, #32]
	ldr q3, [x0, #48]
	ldr q4, [x0, #64]
	ldr q5, [x0, #80]
	ldr q6, [x0, #96]
	ldr q7, [x0, #112]
	ldr q8, [x0, #128]
	ldr q9, [x0, #144]
	ldr q10, [x0, #160]
	ldr q11, [x0, #176]
	ldr q12, [x0, #192]
	ldr q13, [x0, #208]
	ldr q14, [x0, #224]
	ldr q15, [x0, #240]
	ldr q16, [x0, #256]
	ldr q17, [x0, #272]
	ldr q18, [x0, #288]
	ldr q19, [x0, #304]
	ldr q20, [x0, #320]
	ldr q21, [x0, #336]
	ldr q22, [x0, #352]
	ldr q23, [x0, #368]
	ldr q24, [x0, #384]
	adr x16, LVG_KECCAK_RC_PAIRS
	ldr q31, [x16, #0]
	str q31, [x0, #0]
	ldr q31, [x16, #16]
	str q31, [x0, #16]
	ldr q31, [x16, #32]
	str q31, [x0, #32]
	ldr q31, [x16, #48]
	str q31, [x0, #48]
	ldr q31, [x16, #64]
	str q31, [x0, #64]
	ldr q31, [x16, #80]
	str q31, [x0, #80]
	ldr q31, [x16, #96]
	str q31, [x0, #96]
	ldr q31, [x16, #112]
	str q31, [x0, #112]
	ldr q31, [x16, #128]
	str q31, [x0, #128]
	ldr q31, [x16, #144]
	str q31, [x0, #144]
	ldr q31, [x16, #160]
	str q31, [x0, #160]
	ldr q31, [x16, #176]
	str q31, [x0, #176]
	ldr q31, [x16, #192]
	str q31, [x0, #192]
	ldr q31, [x16, #208]
	str q31, [x0, #208]
	ldr q31, [x16, #224]
	str q31, [x0, #224]
	ldr q31, [x16, #240]
	str q31, [x0, #240]
	ldr q31, [x16, #256]
	str q31, [x0, #256]
	ldr q31, [x16, #272]
	str q31, [x0, #272]
	ldr q31, [x16, #288]
	str q31, [x0, #288]
	ldr q31, [x16, #304]
	str q31, [x0, #304]
	ldr q31, [x16, #320]
	str q31, [x0, #320]
	ldr q31, [x16, #336]
	str q31, [x0, #336]
	ldr q31, [x16, #352]
	str q31, [x0, #352]
	ldr q31, [x16, #368]
	str q31, [x0, #368]
	add x16, x0, #0
	movz x17, #12, lsl #0
20:
	eor v26.16b, v1.16b, v6.16b
	eor3 v28.16b, v3.16b, v8.16b, v13.16b
	eor v25.16b, v0.16b, v5.16b
	eor3 v29.16b, v4.16b, v9.16b, v14.16b
	eor v26.16b, v26.16b, v11.16b
	eor3 v27.16b, v2.16b, v7.16b, v12.16b
	eor v25.16b, v25.16b, v10.16b
	eor3 v29.16b, v29.16b, v19.16b, v24.16b
	eor v26.16b, v26.16b, v16.16b
	eor3 v28.16b, v28.16b, v18.16b, v23.16b
	eor v25.16b, v25.16b, v15.16b
	eor3 v27.16b, v27.16b, v17.16b, v22.16b
	eor v26.16b, v26.16b, v21.16b
	eor v25.16b, v25.16b, v20.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	eor v0.16b, v0.16b, v30.16b
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	xar v29.2d, v6.2d, v25.2d, #20
	xar v24.2d, v24.2d, v28.2d, #50
	xar v31.2d, v18.2d, v27.2d, #43
	bic v18.16b, v29.16b, v0.16b
	xar v20.2d, v20.2d, v30.2d, #46
	bic v6.16b, v0.16b, v24.16b
	xar v15.2d, v15.2d, v30.2d, #23
	eor v18.16b, v18.16b, v24.16b
	xar v10.2d, v10.2d, v30.2d, #61
	eor v6.16b, v6.16b, v31.16b
	xar v5.2d, v5.2d, v30.2d, #28
	bic v30.16b, v24.16b, v31.16b
	xar v12.2d, v12.2d, v26.2d, #21
	xar v9.2d, v9.2d, v28.2d, #44
	eor v24.16b, v30.16b, v12.16b
	xar v22.2d, v22.2d, v26.2d, #3
	bic v30.16b, v12.16b, v29.16b
	xar v19.2d, v19.2d, v28.2d, #56
	xar v7.2d, v7.2d, v26.2d, #58
	eor v0.16b, v30.16b, v0.16b
	xar v17.2d, v17.2d, v26.2d, #49
	bic v30.16b, v31.16b, v12.16b
	xar v31.2d, v3.2d, v27.2d, #36
	xar v4.2d, v4.2d, v28.2d, #37
	eor v12.16b, v30.16b, v29.16b
	xar v29.2d, v16.2d, v25.2d, #19
	bic v30.16b, v9.16b, v31.16b
	xar v2.2d, v2.2d, v26.2d, #2
	bic v3.16b, v29.16b, v10.16b
	xar v14.2d, v14.2d, v28.2d, #25
	bic v16.16b, v10.16b, v9.16b
	bcax v10.16b, v10.16b, v22.16b, v29.16b
	eor v3.16b, v3.16b, v9.16b
	eor v9.16b, v30.16b, v22.16b
	eor v16.16b, v16.16b, v31.16b
	bcax v22.16b, v29.16b, v31.16b, v22.16b
	xar v29.2d, v1.2d, v25.2d, #63
	eor v26.16b, v12.16b, v3.16b
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v13.16b, v19.16b, v29.16b, v20.16b
	bcax v1.16b, v31.16b, v20.16b, v19.16b
	bcax v20.16b, v20.16b, v7.16b, v29.16b
	bcax v19.16b, v7.16b, v19.16b, v31.16b
	bcax v7.16b, v29.16b, v31.16b, v7.16b
	xar v31.2d, v23.2d, v27.2d, #8
	eor v26.16b, v26.16b, v19.16b
	xar v29.2d, v11.2d, v25.2d, #54
	bcax v11.16b, v31.16b, v5.16b, v4.16b
	bcax v23.16b, v4.16b, v29.16b, v5.16b
	bcax v5.16b, v5.16b, v17.16b, v29.16b
	bcax v4.16b, v17.16b, v4.16b, v31.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	eor v26.16b, v26.16b, v5.16b
	xar v31.2d, v8.2d, v27.2d, #9
	xar v29.2d, v21.2d, v25.2d, #62
	bcax v21.16b, v31.16b, v15.16b, v14.16b
	bcax v8.16b, v14.16b, v29.16b, v15.16b
	bcax v15.16b, v15.16b, v2.16b, v29.16b
	eor v26.16b, v26.16b, v21.16b
	bcax v14.16b, v2.16b, v14.16b, v31.16b
	bcax v2.16b, v29.16b, v31.16b, v2.16b
	ldr q31, [x16, #0]
	eor3 v29.16b, v18.16b, v9.16b, v20.16b
	eor3 v28.16b, v6.16b, v22.16b, v13.16b
	eor3 v27.16b, v24.16b, v10.16b, v1.16b
	eor v0.16b, v0.16b, v31.16b
	eor3 v29.16b, v29.16b, v11.16b, v2.16b
	eor3 v28.16b, v28.16b, v4.16b, v15.16b
	eor v25.16b, v0.16b, v16.16b
	rax1 v30.2d, v29.2d, v26.2d
	eor3 v27.16b, v27.16b, v17.16b, v8.16b
	eor v25.16b, v25.16b, v7.16b
	rax1 v26.2d, v26.2d, v28.2d
	eor v0.16b, v0.16b, v30.16b
	xar v16.2d, v16.2d, v30.2d, #28
	eor v25.16b, v25.16b, v23.16b
	xar v7.2d, v7.2d, v30.2d, #61
	xar v23.2d, v23.2d, v30.2d, #23
	eor v25.16b, v25.16b, v14.16b
	xar v14.2d, v14.2d, v30.2d, #46
	xar v1.2d, v1.2d, v26.2d, #21
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	xar v29.2d, v3.2d, v25.2d, #20
	xar v2.2d, v2.2d, v28.2d, #50
	xar v31.2d, v4.2d, v27.2d, #43
	bic v4.16b, v29.16b, v0.16b
	bic v3.16b, v0.16b, v2.16b
	xar v9.2d, v9.2d, v28.2d, #44
	bic v30.16b, v2.16b, v31.16b
	xar v8.2d, v8.2d, v26.2d, #3
	eor v4.16b, v4.16b, v2.16b
	xar v11.2d, v11.2d, v28.2d, #56
	eor v2.16b, v30.16b, v1.16b
	xar v10.2d, v10.2d, v26.2d, #58
	bic v30.16b, v1.16b, v29.16b
	xar v18.2d, v18.2d, v28.2d, #37
	eor v3.16b, v3.16b, v31.16b
	xar v17.2d, v17.2d, v26.2d, #49
	eor v0.16b, v30.16b, v0.16b
	xar v24.2d, v24.2d, v26.2d, #2
	bic v30.16b, v31.16b, v1.16b
	xar v31.2d, v6.2d, v27.2d, #36
	xar v20.2d, v20.2d, v28.2d, #25
	eor v1.16b, v30.16b, v29.16b
	xar v29.2d, v5.2d, v25.2d, #19
	bic v30.16b, v9.16b, v31.16b
	bic v5.16b, v7.16b, v9.16b
	bic v6.16b, v29.16b, v7.16b
	bcax v7.16b, v7.16b, v8.16b, v29.16b
	eor v5.16b, v5.16b, v31.16b
	eor v6.16b, v6.16b, v9.16b
	eor v9.16b, v30.16b, v8.16b
	bcax v8.16b, v29.16b, v31.16b, v8.16b
	xar v31.2d, v13.2d, v27.2d, #39
	xar v29.2d, v12.2d, v25.2d, #63
	bcax v12.16b, v31.16b, v14.16b, v11.16b
	bcax v13.16b, v11.16b, v29.16b, v14.16b
	bcax v14.16b, v14.16b, v10.16b, v29.16b
	bcax v11.16b, v10.16b, v11.16b, v31.16b
	bcax v10.16b, v29.16b, v31.16b, v10.16b
	xar v29.2d, v19.2d, v25.2d, #54
	xar v31.2d, v15.2d, v27.2d, #8
	bcax v15.16b, v18.16b, v29.16b, v16.16b
	bcax v19.16b, v31.16b, v16.16b, v18.16b
	bcax v16.16b, v16.16b, v17.16b, v29.16b
	bcax v18.16b, v17.16b, v18.16b, v31.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v22.2d, v27.2d, #9
	bcax v22.16b, v20.16b, v29.16b, v23.16b
	bcax v21.16b, v31.16b, v23.16b, v20.16b
	bcax v23.16b, v23.16b, v24.16b, v29.16b
	bcax v20.16b, v24.16b, v20.16b, v31.16b
	bcax v24.16b, v29.16b, v31.16b, v24.16b
	ldr q31, [x16, #16]
	eor v0.16b, v0.16b, v31.16b
	add x16, x16, #32
	sub x17, x17, #1
	cbnz x17, 20b
	str q0, [x0, #0]
	str q1, [x0, #16]
	str q2, [x0, #32]
	str q3, [x0, #48]
	str q4, [x0, #64]
	str q5, [x0, #80]
	str q6, [x0, #96]
	str q7, [x0, #112]
	str q8, [x0, #128]
	str q9, [x0, #144]
	str q10, [x0, #160]
	str q11, [x0, #176]
	str q12, [x0, #192]
	str q13, [x0, #208]
	str q14, [x0, #224]
	str q15, [x0, #240]
	str q16, [x0, #256]
	str q17, [x0, #272]
	str q18, [x0, #288]
	str q19, [x0, #304]
	str q20, [x0, #320]
	str q21, [x0, #336]
	str q22, [x0, #352]
	str q23, [x0, #368]
	str q24, [x0, #384]
	ldr q8, [x1, #0]
	ldr q9, [x1, #16]
	ldr q10, [x1, #32]
	ldr q11, [x1, #48]
	ldr q12, [x1, #64]
	ldr q13, [x1, #80]
	ldr q14, [x1, #96]
	ldr q15, [x1, #112]
	ret
	.p2align 6







.globl vg_keccak_f1600_x3_sha3
.globl _vg_keccak_f1600_x3_sha3
.p2align 6
vg_keccak_f1600_x3_sha3:
_vg_keccak_f1600_x3_sha3:
	sub sp, sp, #128
	str q8, [x2, #0]
	str q9, [x2, #16]
	str q10, [x2, #32]
	str q11, [x2, #48]
	str q12, [x2, #64]
	str q13, [x2, #80]
	str q14, [x2, #96]
	str q15, [x2, #112]
	str x19, [sp, #0]
	str x20, [sp, #8]
	str x21, [sp, #16]
	str x22, [sp, #24]
	str x23, [sp, #32]
	str x24, [sp, #40]
	str x25, [sp, #48]
	str x26, [sp, #56]
	str x27, [sp, #64]
	str x28, [sp, #72]
	str x30, [sp, #80]
	str x0, [sp, #88]
	str x1, [sp, #96]
	str x2, [sp, #104]
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	ldr q2, [x0, #32]
	ldr q3, [x0, #48]
	ldr q4, [x0, #64]
	ldr q5, [x0, #80]
	ldr q6, [x0, #96]
	ldr q7, [x0, #112]
	ldr q8, [x0, #128]
	ldr q9, [x0, #144]
	ldr q10, [x0, #160]
	ldr q11, [x0, #176]
	ldr q12, [x0, #192]
	ldr q13, [x0, #208]
	ldr q14, [x0, #224]
	ldr q15, [x0, #240]
	ldr q16, [x0, #256]
	ldr q17, [x0, #272]
	ldr q18, [x0, #288]
	ldr q19, [x0, #304]
	ldr q20, [x0, #320]
	ldr q21, [x0, #336]
	ldr q22, [x0, #352]
	ldr q23, [x0, #368]
	ldr q24, [x0, #384]
	adr x16, LVG_KECCAK_RC
	ldr q31, [x16, #0]
	str q31, [x0, #32]
	ldr q31, [x16, #16]
	str q31, [x0, #48]
	ldr q31, [x16, #32]
	str q31, [x0, #64]
	ldr q31, [x16, #48]
	str q31, [x0, #80]
	ldr q31, [x16, #64]
	str q31, [x0, #96]
	ldr q31, [x16, #80]
	str q31, [x0, #112]
	ldr q31, [x16, #96]
	str q31, [x0, #128]
	ldr q31, [x16, #112]
	str q31, [x0, #144]
	ldr q31, [x16, #128]
	str q31, [x0, #160]
	ldr q31, [x16, #144]
	str q31, [x0, #176]
	ldr q31, [x16, #160]
	str q31, [x0, #192]
	ldr q31, [x16, #176]
	str q31, [x0, #208]
	movz x16, #12, lsl #0
	str x16, [sp, #112]
	add x30, x0, #0
	ldr x0, [x1, #0]
	ldr x2, [x1, #16]
	ldr x3, [x1, #24]
	ldr x4, [x1, #32]
	ldr x5, [x1, #40]
	ldr x6, [x1, #48]
	ldr x7, [x1, #56]
	ldr x8, [x1, #64]
	ldr x9, [x1, #72]
	ldr x10, [x1, #80]
	ldr x11, [x1, #88]
	ldr x12, [x1, #96]
	ldr x13, [x1, #104]
	ldr x14, [x1, #112]
	ldr x15, [x1, #120]
	ldr x19, [x1, #128]
	ldr x20, [x1, #136]
	ldr x21, [x1, #144]
	ldr x22, [x1, #152]
	ldr x23, [x1, #160]
	ldr x24, [x1, #168]
	ldr x25, [x1, #176]
	ldr x26, [x1, #184]
	ldr x27, [x1, #192]
	ldr x1, [x1, #8]
20:
	eor v26.16b, v1.16b, v6.16b
	eor x28, x1, x6
	eor x28, x28, x11
	eor3 v29.16b, v4.16b, v9.16b, v14.16b
	eor x28, x28, x19
	eor x28, x28, x24
	eor v25.16b, v0.16b, v5.16b
	eor x16, x0, x5
	eor3 v28.16b, v3.16b, v8.16b, v13.16b
	eor x16, x16, x10
	eor x16, x16, x15
	eor v26.16b, v26.16b, v11.16b
	eor x16, x16, x23
	eor x17, x2, x7
	eor3 v27.16b, v2.16b, v7.16b, v12.16b
	eor x17, x17, x12
	eor v25.16b, v25.16b, v10.16b
	eor x17, x17, x20
	eor x17, x17, x25
	eor3 v29.16b, v29.16b, v19.16b, v24.16b
	str x1, [x30, #0]
	eor x1, x3, x8
	eor v26.16b, v26.16b, v16.16b
	eor x1, x1, x13
	eor3 v28.16b, v28.16b, v18.16b, v23.16b
	eor x1, x1, x21
	eor x1, x1, x26
	eor v25.16b, v25.16b, v15.16b
	str x11, [x30, #8]
	eor x11, x4, x9
	eor3 v27.16b, v27.16b, v17.16b, v22.16b
	eor x11, x11, x14
	eor v26.16b, v26.16b, v21.16b
	eor x11, x11, x22
	eor x11, x11, x27
	eor v25.16b, v25.16b, v20.16b
	str x24, [x30, #16]
	eor x24, x11, x28, ror #63
	rax1 v30.2d, v29.2d, v26.2d
	eor x28, x28, x1, ror #63
	rax1 v26.2d, v26.2d, v28.2d
	eor x1, x1, x16, ror #63
	eor x16, x16, x17, ror #63
	rax1 v28.2d, v28.2d, v25.2d
	eor x17, x17, x11, ror #63
	eor x0, x0, x24
	eor v0.16b, v0.16b, v30.16b
	eor x5, x5, x24
	rax1 v25.2d, v25.2d, v27.2d
	ror x5, x5, #28
	eor x10, x10, x24
	rax1 v27.2d, v27.2d, v29.2d
	ror x10, x10, #61
	xar v29.2d, v6.2d, v25.2d, #20
	eor x15, x15, x24
	ror x15, x15, #23
	xar v24.2d, v24.2d, v28.2d, #50
	eor x23, x23, x24
	ror x23, x23, #46
	xar v31.2d, v18.2d, v27.2d, #43
	eor x2, x2, x28
	bic v18.16b, v29.16b, v0.16b
	ror x2, x2, #2
	eor x7, x7, x28
	xar v15.2d, v15.2d, v30.2d, #23
	ror x7, x7, #58
	eor x12, x12, x28
	bic v6.16b, v0.16b, v24.16b
	ror x12, x12, #21
	xar v20.2d, v20.2d, v30.2d, #46
	eor x20, x20, x28
	ror x20, x20, #49
	eor v18.16b, v18.16b, v24.16b
	eor x25, x25, x28
	ror x25, x25, #3
	xar v12.2d, v12.2d, v26.2d, #21
	eor x3, x3, x17
	eor v6.16b, v6.16b, v31.16b
	ror x3, x3, #36
	eor x8, x8, x17
	xar v5.2d, v5.2d, v30.2d, #28
	ror x8, x8, #9
	eor x13, x13, x17
	xar v10.2d, v10.2d, v30.2d, #61
	ror x13, x13, #39
	bic v30.16b, v24.16b, v31.16b
	eor x21, x21, x17
	ror x21, x21, #43
	xar v9.2d, v9.2d, v28.2d, #44
	eor x26, x26, x17
	ror x26, x26, #8
	eor v24.16b, v30.16b, v12.16b
	eor x4, x4, x1
	xar v22.2d, v22.2d, v26.2d, #3
	ror x4, x4, #37
	eor x9, x9, x1
	bic v30.16b, v12.16b, v29.16b
	ror x9, x9, #44
	eor x14, x14, x1
	xar v7.2d, v7.2d, v26.2d, #58
	ror x14, x14, #25
	xar v19.2d, v19.2d, v28.2d, #56
	eor x22, x22, x1
	ror x22, x22, #56
	eor v0.16b, v30.16b, v0.16b
	eor x27, x27, x1
	xar v17.2d, v17.2d, v26.2d, #49
	ror x27, x27, #50
	eor x11, x6, x16
	bic v30.16b, v31.16b, v12.16b
	ror x11, x11, #20
	bic x24, x21, x12, ror #0
	xar v31.2d, v3.2d, v27.2d, #36
	bic x28, x27, x21, ror #0
	xar v4.2d, v4.2d, v28.2d, #37
	bic x6, x0, x27, ror #0
	eor x6, x21, x6
	eor v12.16b, v30.16b, v29.16b
	bic x21, x11, x0, ror #0
	eor x21, x27, x21
	xar v29.2d, v16.2d, v25.2d, #19
	eor x27, x12, x28
	bic v30.16b, v9.16b, v31.16b
	bic x28, x12, x11, ror #0
	eor x12, x11, x24
	xar v14.2d, v14.2d, v28.2d, #25
	eor x0, x0, x28
	eor x11, x19, x16
	bic v3.16b, v29.16b, v10.16b
	ror x11, x11, #19
	xar v2.2d, v2.2d, v26.2d, #2
	bic x24, x3, x25, ror #0
	bic x28, x9, x3, ror #0
	bic v16.16b, v10.16b, v9.16b
	bic x19, x10, x9, ror #0
	eor x19, x3, x19
	bcax v10.16b, v10.16b, v22.16b, v29.16b
	bic x3, x11, x10, ror #0
	eor v3.16b, v3.16b, v9.16b
	eor x3, x9, x3
	eor x9, x25, x28
	eor v9.16b, v30.16b, v22.16b
	bic x28, x25, x11, ror #0
	eor x25, x11, x24
	bcax v22.16b, v29.16b, v31.16b, v22.16b
	eor x10, x10, x28
	eor v16.16b, v16.16b, v31.16b
	ldr x11, [x30, #0]
	eor x11, x11, x16
	xar v29.2d, v1.2d, v25.2d, #63
	ror x11, x11, #63
	bic x24, x13, x7, ror #0
	eor v26.16b, v12.16b, v3.16b
	bic x28, x22, x13, ror #0
	xar v31.2d, v13.2d, v27.2d, #39
	bic x1, x23, x22, ror #0
	eor x1, x13, x1
	bcax v13.16b, v19.16b, v29.16b, v20.16b
	bic x13, x11, x23, ror #0
	bcax v1.16b, v31.16b, v20.16b, v19.16b
	eor x13, x22, x13
	eor x22, x7, x28
	bcax v19.16b, v7.16b, v19.16b, v31.16b
	bic x28, x7, x11, ror #0
	eor x7, x11, x24
	bcax v20.16b, v20.16b, v7.16b, v29.16b
	eor x23, x23, x28
	bcax v7.16b, v29.16b, v31.16b, v7.16b
	ldr x24, [x30, #8]
	eor x24, x24, x16
	eor v26.16b, v26.16b, v19.16b
	ror x24, x24, #54
	bic x28, x26, x20, ror #0
	xar v31.2d, v23.2d, v27.2d, #8
	bic x17, x4, x26, ror #0
	xar v29.2d, v11.2d, v25.2d, #54
	bic x11, x5, x4, ror #0
	eor x11, x26, x11
	bcax v11.16b, v31.16b, v5.16b, v4.16b
	bic x26, x24, x5, ror #0
	eor x26, x4, x26
	bcax v23.16b, v4.16b, v29.16b, v5.16b
	eor x4, x20, x17
	bcax v5.16b, v5.16b, v17.16b, v29.16b
	bic x17, x20, x24, ror #0
	eor x20, x24, x28
	bcax v4.16b, v17.16b, v4.16b, v31.16b
	eor x5, x5, x17
	ldr x28, [x30, #16]
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	eor x28, x28, x16
	eor v26.16b, v26.16b, v5.16b
	ror x28, x28, #62
	bic x17, x8, x2, ror #0
	xar v29.2d, v21.2d, v25.2d, #62
	bic x16, x14, x8, ror #0
	bic x24, x15, x14, ror #0
	xar v31.2d, v8.2d, v27.2d, #9
	eor x24, x8, x24
	bcax v8.16b, v14.16b, v29.16b, v15.16b
	bic x8, x28, x15, ror #0
	eor x8, x14, x8
	bcax v21.16b, v31.16b, v15.16b, v14.16b
	eor x14, x2, x16
	bic x16, x2, x28, ror #0
	bcax v14.16b, v2.16b, v14.16b, v31.16b
	eor x2, x28, x17
	bcax v15.16b, v15.16b, v2.16b, v29.16b
	eor x15, x15, x16
	ldr x16, [x30, #32]
	eor v26.16b, v26.16b, v21.16b
	eor x0, x0, x16
	bcax v2.16b, v29.16b, v31.16b, v2.16b
	eor x28, x12, x3
	eor x28, x28, x22
	ldr q31, [x30, #32]
	eor x28, x28, x5
	eor x28, x28, x24
	eor3 v29.16b, v18.16b, v9.16b, v20.16b
	eor x16, x0, x19
	eor3 v28.16b, v6.16b, v22.16b, v13.16b
	eor x16, x16, x7
	eor x16, x16, x26
	eor3 v27.16b, v24.16b, v10.16b, v1.16b
	eor x16, x16, x14
	eor x17, x27, x10
	trn1 v31.2d, v31.2d, v31.2d
	eor x17, x17, x1
	eor3 v28.16b, v28.16b, v4.16b, v15.16b
	eor x17, x17, x20
	eor x17, x17, x8
	eor3 v29.16b, v29.16b, v11.16b, v2.16b
	str x12, [x30, #0]
	eor x12, x6, x25
	eor v0.16b, v0.16b, v31.16b
	eor x12, x12, x13
	eor3 v27.16b, v27.16b, v17.16b, v8.16b
	eor x12, x12, x4
	eor x12, x12, x15
	rax1 v30.2d, v29.2d, v26.2d
	str x22, [x30, #8]
	eor x22, x21, x9
	eor v25.16b, v0.16b, v16.16b
	eor x22, x22, x23
	rax1 v26.2d, v26.2d, v28.2d
	eor x22, x22, x11
	eor x22, x22, x2
	eor v0.16b, v0.16b, v30.16b
	str x24, [x30, #16]
	eor x24, x22, x28, ror #63
	xar v16.2d, v16.2d, v30.2d, #28
	eor x28, x28, x12, ror #63
	eor v25.16b, v25.16b, v7.16b
	eor x12, x12, x16, ror #63
	eor x16, x16, x17, ror #63
	xar v7.2d, v7.2d, v30.2d, #61
	eor x17, x17, x22, ror #63
	eor x0, x0, x24
	xar v1.2d, v1.2d, v26.2d, #21
	eor x19, x19, x24
	eor v25.16b, v25.16b, v23.16b
	ror x19, x19, #28
	eor x7, x7, x24
	xar v23.2d, v23.2d, v30.2d, #23
	ror x7, x7, #61
	xar v8.2d, v8.2d, v26.2d, #3
	eor x26, x26, x24
	ror x26, x26, #23
	eor v25.16b, v25.16b, v14.16b
	eor x14, x14, x24
	ror x14, x14, #46
	xar v14.2d, v14.2d, v30.2d, #46
	eor x27, x27, x28
	xar v10.2d, v10.2d, v26.2d, #58
	ror x27, x27, #2
	eor x10, x10, x28
	rax1 v28.2d, v28.2d, v25.2d
	ror x10, x10, #58
	eor x1, x1, x28
	rax1 v25.2d, v25.2d, v27.2d
	ror x1, x1, #21
	rax1 v27.2d, v27.2d, v29.2d
	eor x20, x20, x28
	ror x20, x20, #49
	xar v29.2d, v3.2d, v25.2d, #20
	eor x8, x8, x28
	ror x8, x8, #3
	xar v2.2d, v2.2d, v28.2d, #50
	eor x6, x6, x17
	xar v31.2d, v4.2d, v27.2d, #43
	ror x6, x6, #36
	eor x25, x25, x17
	bic v4.16b, v29.16b, v0.16b
	ror x25, x25, #9
	eor x13, x13, x17
	bic v3.16b, v0.16b, v2.16b
	ror x13, x13, #39
	xar v9.2d, v9.2d, v28.2d, #44
	eor x4, x4, x17
	ror x4, x4, #43
	bic v30.16b, v2.16b, v31.16b
	eor x15, x15, x17
	ror x15, x15, #8
	xar v11.2d, v11.2d, v28.2d, #56
	eor x21, x21, x12
	eor v4.16b, v4.16b, v2.16b
	ror x21, x21, #37
	eor x9, x9, x12
	xar v17.2d, v17.2d, v26.2d, #49
	ror x9, x9, #44
	eor x23, x23, x12
	eor v2.16b, v30.16b, v1.16b
	ror x23, x23, #25
	xar v18.2d, v18.2d, v28.2d, #37
	eor x11, x11, x12
	ror x11, x11, #56
	bic v30.16b, v1.16b, v29.16b
	eor x2, x2, x12
	xar v20.2d, v20.2d, v28.2d, #25
	ror x2, x2, #50
	eor x22, x3, x16
	eor v3.16b, v3.16b, v31.16b
	ror x22, x22, #20
	bic x24, x4, x1, ror #0
	xar v24.2d, v24.2d, v26.2d, #2
	bic x28, x2, x4, ror #0
	eor v0.16b, v30.16b, v0.16b
	bic x3, x0, x2, ror #0
	eor x3, x4, x3
	bic v30.16b, v31.16b, v1.16b
	bic x4, x22, x0, ror #0
	eor x4, x2, x4
	xar v31.2d, v6.2d, v27.2d, #36
	eor x2, x1, x28
	eor v1.16b, v30.16b, v29.16b
	bic x28, x1, x22, ror #0
	eor x1, x22, x24
	xar v29.2d, v5.2d, v25.2d, #19
	eor x0, x0, x28
	eor x22, x5, x16
	bic v5.16b, v7.16b, v9.16b
	ror x22, x22, #19
	bic v30.16b, v9.16b, v31.16b
	bic x24, x6, x8, ror #0
	bic x28, x9, x6, ror #0
	bic v6.16b, v29.16b, v7.16b
	bic x5, x7, x9, ror #0
	eor x5, x6, x5
	bcax v7.16b, v7.16b, v8.16b, v29.16b
	bic x6, x22, x7, ror #0
	eor v5.16b, v5.16b, v31.16b
	eor x6, x9, x6
	eor x9, x8, x28
	eor v6.16b, v6.16b, v9.16b
	bic x28, x8, x22, ror #0
	eor x8, x22, x24
	eor v9.16b, v30.16b, v8.16b
	eor x7, x7, x28
	bcax v8.16b, v29.16b, v31.16b, v8.16b
	ldr x22, [x30, #0]
	eor x22, x22, x16
	xar v31.2d, v13.2d, v27.2d, #39
	ror x22, x22, #63
	bic x24, x13, x10, ror #0
	xar v29.2d, v12.2d, v25.2d, #63
	bic x28, x11, x13, ror #0
	bcax v12.16b, v31.16b, v14.16b, v11.16b
	bic x12, x14, x11, ror #0
	eor x12, x13, x12
	bcax v13.16b, v11.16b, v29.16b, v14.16b
	bic x13, x22, x14, ror #0
	bcax v11.16b, v10.16b, v11.16b, v31.16b
	eor x13, x11, x13
	eor x11, x10, x28
	bcax v14.16b, v14.16b, v10.16b, v29.16b
	bic x28, x10, x22, ror #0
	eor x10, x22, x24
	bcax v10.16b, v29.16b, v31.16b, v10.16b
	eor x14, x14, x28
	xar v31.2d, v15.2d, v27.2d, #8
	ldr x24, [x30, #8]
	eor x24, x24, x16
	xar v29.2d, v19.2d, v25.2d, #54
	ror x24, x24, #54
	bic x28, x15, x20, ror #0
	bcax v19.16b, v31.16b, v16.16b, v18.16b
	bic x17, x21, x15, ror #0
	bcax v15.16b, v18.16b, v29.16b, v16.16b
	bic x22, x19, x21, ror #0
	eor x22, x15, x22
	bcax v18.16b, v17.16b, v18.16b, v31.16b
	bic x15, x24, x19, ror #0
	eor x15, x21, x15
	bcax v16.16b, v16.16b, v17.16b, v29.16b
	eor x21, x20, x17
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	bic x17, x20, x24, ror #0
	eor x20, x24, x28
	xar v29.2d, v21.2d, v25.2d, #62
	eor x19, x19, x17
	ldr x28, [x30, #16]
	xar v31.2d, v22.2d, v27.2d, #9
	eor x28, x28, x16
	bcax v22.16b, v20.16b, v29.16b, v23.16b
	ror x28, x28, #62
	bic x17, x25, x27, ror #0
	bcax v21.16b, v31.16b, v23.16b, v20.16b
	bic x16, x23, x25, ror #0
	bic x24, x26, x23, ror #0
	bcax v23.16b, v23.16b, v24.16b, v29.16b
	eor x24, x25, x24
	bcax v20.16b, v24.16b, v20.16b, v31.16b
	bic x25, x28, x26, ror #0
	eor x25, x23, x25
	bcax v24.16b, v29.16b, v31.16b, v24.16b
	eor x23, x27, x16
	bic x16, x27, x28, ror #0
	ldr q31, [x30, #32]
	eor x27, x28, x17
	trn2 v31.2d, v31.2d, v31.2d
	eor x26, x26, x16
	ldr x16, [x30, #40]
	eor v0.16b, v0.16b, v31.16b
	eor x0, x0, x16
	add x30, x30, #16
	ldr x16, [sp, #112]
	sub x16, x16, #1
	str x16, [sp, #112]
	cbnz x16, 20b
	ldr x16, [sp, #96]
	str x0, [x16, #0]
	str x1, [x16, #8]
	str x2, [x16, #16]
	str x3, [x16, #24]
	str x4, [x16, #32]
	str x5, [x16, #40]
	str x6, [x16, #48]
	str x7, [x16, #56]
	str x8, [x16, #64]
	str x9, [x16, #72]
	str x10, [x16, #80]
	str x11, [x16, #88]
	str x12, [x16, #96]
	str x13, [x16, #104]
	str x14, [x16, #112]
	str x15, [x16, #120]
	str x19, [x16, #128]
	str x20, [x16, #136]
	str x21, [x16, #144]
	str x22, [x16, #152]
	str x23, [x16, #160]
	str x24, [x16, #168]
	str x25, [x16, #176]
	str x26, [x16, #184]
	str x27, [x16, #192]
	ldr x0, [sp, #88]
	str q0, [x0, #0]
	str q1, [x0, #16]
	str q2, [x0, #32]
	str q3, [x0, #48]
	str q4, [x0, #64]
	str q5, [x0, #80]
	str q6, [x0, #96]
	str q7, [x0, #112]
	str q8, [x0, #128]
	str q9, [x0, #144]
	str q10, [x0, #160]
	str q11, [x0, #176]
	str q12, [x0, #192]
	str q13, [x0, #208]
	str q14, [x0, #224]
	str q15, [x0, #240]
	str q16, [x0, #256]
	str q17, [x0, #272]
	str q18, [x0, #288]
	str q19, [x0, #304]
	str q20, [x0, #320]
	str q21, [x0, #336]
	str q22, [x0, #352]
	str q23, [x0, #368]
	str q24, [x0, #384]
	ldr x2, [sp, #104]
	ldr q8, [x2, #0]
	ldr q9, [x2, #16]
	ldr q10, [x2, #32]
	ldr q11, [x2, #48]
	ldr q12, [x2, #64]
	ldr q13, [x2, #80]
	ldr q14, [x2, #96]
	ldr q15, [x2, #112]
	ldr x19, [sp, #0]
	ldr x20, [sp, #8]
	ldr x21, [sp, #16]
	ldr x22, [sp, #24]
	ldr x23, [sp, #32]
	ldr x24, [sp, #40]
	ldr x25, [sp, #48]
	ldr x26, [sp, #56]
	ldr x27, [sp, #64]
	ldr x28, [sp, #72]
	ldr x30, [sp, #80]
	add sp, sp, #128
	ret
	.p2align 6







.globl vg_keccak_f1600_sha3
.globl _vg_keccak_f1600_sha3
.p2align 6
vg_keccak_f1600_sha3:
_vg_keccak_f1600_sha3:
	str q8, [x1, #384]
	str q9, [x1, #400]
	str q10, [x1, #416]
	str q11, [x1, #432]
	str q12, [x1, #448]
	str q13, [x1, #464]
	str q14, [x1, #480]
	str q15, [x1, #496]
	adr x16, LVG_KECCAK_RC_PAIRS
	ldr q31, [x16, #0]
	str q31, [x1, #0]
	ldr q31, [x16, #16]
	str q31, [x1, #16]
	ldr q31, [x16, #32]
	str q31, [x1, #32]
	ldr q31, [x16, #48]
	str q31, [x1, #48]
	ldr q31, [x16, #64]
	str q31, [x1, #64]
	ldr q31, [x16, #80]
	str q31, [x1, #80]
	ldr q31, [x16, #96]
	str q31, [x1, #96]
	ldr q31, [x16, #112]
	str q31, [x1, #112]
	ldr q31, [x16, #128]
	str q31, [x1, #128]
	ldr q31, [x16, #144]
	str q31, [x1, #144]
	ldr q31, [x16, #160]
	str q31, [x1, #160]
	ldr q31, [x16, #176]
	str q31, [x1, #176]
	ldr q31, [x16, #192]
	str q31, [x1, #192]
	ldr q31, [x16, #208]
	str q31, [x1, #208]
	ldr q31, [x16, #224]
	str q31, [x1, #224]
	ldr q31, [x16, #240]
	str q31, [x1, #240]
	ldr q31, [x16, #256]
	str q31, [x1, #256]
	ldr q31, [x16, #272]
	str q31, [x1, #272]
	ldr q31, [x16, #288]
	str q31, [x1, #288]
	ldr q31, [x16, #304]
	str q31, [x1, #304]
	ldr q31, [x16, #320]
	str q31, [x1, #320]
	ldr q31, [x16, #336]
	str q31, [x1, #336]
	ldr q31, [x16, #352]
	str q31, [x1, #352]
	ldr q31, [x16, #368]
	str q31, [x1, #368]
	ldr q0, [x0, #0]
	ext v1.16b, v0.16b, v0.16b, #8
	ldr q2, [x0, #16]
	ext v3.16b, v2.16b, v2.16b, #8
	ldr q4, [x0, #32]
	ext v5.16b, v4.16b, v4.16b, #8
	ldr q6, [x0, #48]
	ext v7.16b, v6.16b, v6.16b, #8
	ldr q8, [x0, #64]
	ext v9.16b, v8.16b, v8.16b, #8
	ldr q10, [x0, #80]
	ext v11.16b, v10.16b, v10.16b, #8
	ldr q12, [x0, #96]
	ext v13.16b, v12.16b, v12.16b, #8
	ldr q14, [x0, #112]
	ext v15.16b, v14.16b, v14.16b, #8
	ldr q16, [x0, #128]
	ext v17.16b, v16.16b, v16.16b, #8
	ldr q18, [x0, #144]
	ext v19.16b, v18.16b, v18.16b, #8
	ldr q20, [x0, #160]
	ext v21.16b, v20.16b, v20.16b, #8
	ldr q22, [x0, #176]
	ext v23.16b, v22.16b, v22.16b, #8
	ldr x16, [x0, #192]
	dup v24.2d, x16
	add x16, x1, #0
	movz x17, #12, lsl #0
20:
	eor3 v25.16b, v0.16b, v5.16b, v10.16b
	eor3 v25.16b, v25.16b, v15.16b, v20.16b
	eor3 v26.16b, v1.16b, v6.16b, v11.16b
	eor3 v26.16b, v26.16b, v16.16b, v21.16b
	eor3 v27.16b, v2.16b, v7.16b, v12.16b
	eor3 v27.16b, v27.16b, v17.16b, v22.16b
	eor3 v28.16b, v3.16b, v8.16b, v13.16b
	eor3 v28.16b, v28.16b, v18.16b, v23.16b
	eor3 v29.16b, v4.16b, v9.16b, v14.16b
	eor3 v29.16b, v29.16b, v19.16b, v24.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	eor v0.16b, v0.16b, v30.16b
	xar v5.2d, v5.2d, v30.2d, #28
	xar v10.2d, v10.2d, v30.2d, #61
	xar v15.2d, v15.2d, v30.2d, #23
	xar v20.2d, v20.2d, v30.2d, #46
	xar v2.2d, v2.2d, v26.2d, #2
	xar v7.2d, v7.2d, v26.2d, #58
	xar v12.2d, v12.2d, v26.2d, #21
	xar v17.2d, v17.2d, v26.2d, #49
	xar v22.2d, v22.2d, v26.2d, #3
	xar v4.2d, v4.2d, v28.2d, #37
	xar v9.2d, v9.2d, v28.2d, #44
	xar v14.2d, v14.2d, v28.2d, #25
	xar v19.2d, v19.2d, v28.2d, #56
	xar v24.2d, v24.2d, v28.2d, #50
	xar v29.2d, v6.2d, v25.2d, #20
	xar v31.2d, v18.2d, v27.2d, #43
	bcax v6.16b, v31.16b, v0.16b, v24.16b
	bcax v18.16b, v24.16b, v29.16b, v0.16b
	bcax v24.16b, v12.16b, v24.16b, v31.16b
	bcax v0.16b, v0.16b, v12.16b, v29.16b
	bcax v12.16b, v29.16b, v31.16b, v12.16b
	xar v29.2d, v16.2d, v25.2d, #19
	xar v31.2d, v3.2d, v27.2d, #36
	bcax v16.16b, v31.16b, v10.16b, v9.16b
	bcax v3.16b, v9.16b, v29.16b, v10.16b
	bcax v9.16b, v22.16b, v9.16b, v31.16b
	bcax v10.16b, v10.16b, v22.16b, v29.16b
	bcax v22.16b, v29.16b, v31.16b, v22.16b
	xar v29.2d, v1.2d, v25.2d, #63
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v1.16b, v31.16b, v20.16b, v19.16b
	bcax v13.16b, v19.16b, v29.16b, v20.16b
	bcax v19.16b, v7.16b, v19.16b, v31.16b
	bcax v20.16b, v20.16b, v7.16b, v29.16b
	bcax v7.16b, v29.16b, v31.16b, v7.16b
	xar v29.2d, v11.2d, v25.2d, #54
	xar v31.2d, v23.2d, v27.2d, #8
	bcax v11.16b, v31.16b, v5.16b, v4.16b
	bcax v23.16b, v4.16b, v29.16b, v5.16b
	bcax v4.16b, v17.16b, v4.16b, v31.16b
	bcax v5.16b, v5.16b, v17.16b, v29.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v8.2d, v27.2d, #9
	bcax v21.16b, v31.16b, v15.16b, v14.16b
	bcax v8.16b, v14.16b, v29.16b, v15.16b
	bcax v14.16b, v2.16b, v14.16b, v31.16b
	bcax v15.16b, v15.16b, v2.16b, v29.16b
	bcax v2.16b, v29.16b, v31.16b, v2.16b
	ldr q31, [x16, #0]
	eor v0.16b, v0.16b, v31.16b
	eor3 v25.16b, v0.16b, v16.16b, v7.16b
	eor3 v25.16b, v25.16b, v23.16b, v14.16b
	eor3 v26.16b, v12.16b, v3.16b, v19.16b
	eor3 v26.16b, v26.16b, v5.16b, v21.16b
	eor3 v27.16b, v24.16b, v10.16b, v1.16b
	eor3 v27.16b, v27.16b, v17.16b, v8.16b
	eor3 v28.16b, v6.16b, v22.16b, v13.16b
	eor3 v28.16b, v28.16b, v4.16b, v15.16b
	eor3 v29.16b, v18.16b, v9.16b, v20.16b
	eor3 v29.16b, v29.16b, v11.16b, v2.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	eor v0.16b, v0.16b, v30.16b
	xar v16.2d, v16.2d, v30.2d, #28
	xar v7.2d, v7.2d, v30.2d, #61
	xar v23.2d, v23.2d, v30.2d, #23
	xar v14.2d, v14.2d, v30.2d, #46
	xar v24.2d, v24.2d, v26.2d, #2
	xar v10.2d, v10.2d, v26.2d, #58
	xar v1.2d, v1.2d, v26.2d, #21
	xar v17.2d, v17.2d, v26.2d, #49
	xar v8.2d, v8.2d, v26.2d, #3
	xar v18.2d, v18.2d, v28.2d, #37
	xar v9.2d, v9.2d, v28.2d, #44
	xar v20.2d, v20.2d, v28.2d, #25
	xar v11.2d, v11.2d, v28.2d, #56
	xar v2.2d, v2.2d, v28.2d, #50
	xar v29.2d, v3.2d, v25.2d, #20
	xar v31.2d, v4.2d, v27.2d, #43
	bcax v3.16b, v31.16b, v0.16b, v2.16b
	bcax v4.16b, v2.16b, v29.16b, v0.16b
	bcax v2.16b, v1.16b, v2.16b, v31.16b
	bcax v0.16b, v0.16b, v1.16b, v29.16b
	bcax v1.16b, v29.16b, v31.16b, v1.16b
	xar v29.2d, v5.2d, v25.2d, #19
	xar v31.2d, v6.2d, v27.2d, #36
	bcax v5.16b, v31.16b, v7.16b, v9.16b
	bcax v6.16b, v9.16b, v29.16b, v7.16b
	bcax v9.16b, v8.16b, v9.16b, v31.16b
	bcax v7.16b, v7.16b, v8.16b, v29.16b
	bcax v8.16b, v29.16b, v31.16b, v8.16b
	xar v29.2d, v12.2d, v25.2d, #63
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v12.16b, v31.16b, v14.16b, v11.16b
	bcax v13.16b, v11.16b, v29.16b, v14.16b
	bcax v11.16b, v10.16b, v11.16b, v31.16b
	bcax v14.16b, v14.16b, v10.16b, v29.16b
	bcax v10.16b, v29.16b, v31.16b, v10.16b
	xar v29.2d, v19.2d, v25.2d, #54
	xar v31.2d, v15.2d, v27.2d, #8
	bcax v19.16b, v31.16b, v16.16b, v18.16b
	bcax v15.16b, v18.16b, v29.16b, v16.16b
	bcax v18.16b, v17.16b, v18.16b, v31.16b
	bcax v16.16b, v16.16b, v17.16b, v29.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v22.2d, v27.2d, #9
	bcax v21.16b, v31.16b, v23.16b, v20.16b
	bcax v22.16b, v20.16b, v29.16b, v23.16b
	bcax v20.16b, v24.16b, v20.16b, v31.16b
	bcax v23.16b, v23.16b, v24.16b, v29.16b
	bcax v24.16b, v29.16b, v31.16b, v24.16b
	ldr q31, [x16, #16]
	eor v0.16b, v0.16b, v31.16b
	add x16, x16, #32
	sub x17, x17, #1
	cbnz x17, 20b
	zip1 v25.2d, v0.2d, v1.2d
	str q25, [x0, #0]
	zip1 v25.2d, v2.2d, v3.2d
	str q25, [x0, #16]
	zip1 v25.2d, v4.2d, v5.2d
	str q25, [x0, #32]
	zip1 v25.2d, v6.2d, v7.2d
	str q25, [x0, #48]
	zip1 v25.2d, v8.2d, v9.2d
	str q25, [x0, #64]
	zip1 v25.2d, v10.2d, v11.2d
	str q25, [x0, #80]
	zip1 v25.2d, v12.2d, v13.2d
	str q25, [x0, #96]
	zip1 v25.2d, v14.2d, v15.2d
	str q25, [x0, #112]
	zip1 v25.2d, v16.2d, v17.2d
	str q25, [x0, #128]
	zip1 v25.2d, v18.2d, v19.2d
	str q25, [x0, #144]
	zip1 v25.2d, v20.2d, v21.2d
	str q25, [x0, #160]
	zip1 v25.2d, v22.2d, v23.2d
	str q25, [x0, #176]
	umov x16, v24.d[0]
	str x16, [x0, #192]
	ldr q8, [x1, #384]
	ldr q9, [x1, #400]
	ldr q10, [x1, #416]
	ldr q11, [x1, #432]
	ldr q12, [x1, #448]
	ldr q13, [x1, #464]
	ldr q14, [x1, #480]
	ldr q15, [x1, #496]
	ret
	.p2align 6







.globl vg_keccak_f1600
.globl _vg_keccak_f1600
.p2align 6
vg_keccak_f1600:
_vg_keccak_f1600:
	dup v16.2d, x19
	dup v17.2d, x20
	dup v18.2d, x21
	dup v19.2d, x22
	dup v20.2d, x23
	dup v21.2d, x24
	dup v22.2d, x25
	dup v23.2d, x26
	dup v24.2d, x27
	dup v25.2d, x28
	dup v26.2d, x30
	dup v29.2d, x0
	dup v30.2d, x1
	umov x16, v29.d[0]
	ldr x0, [x16, #0]
	ldr x1, [x16, #8]
	ror x1, x1, #18
	ldr x2, [x16, #16]
	ror x2, x2, #33
	ldr x3, [x16, #24]
	ldr x4, [x16, #32]
	ror x4, x4, #33
	ldr x5, [x16, #40]
	ror x5, x5, #28
	ldr x6, [x16, #48]
	ror x6, x6, #38
	ldr x7, [x16, #56]
	ror x7, x7, #18
	ldr x8, [x16, #64]
	ror x8, x8, #28
	ldr x9, [x16, #72]
	ror x9, x9, #18
	ldr x10, [x16, #80]
	ror x10, x10, #56
	ldr x11, [x16, #88]
	ror x11, x11, #31
	ldr x12, [x16, #96]
	ror x12, x12, #49
	ldr x13, [x16, #104]
	ror x13, x13, #31
	ldr x14, [x16, #112]
	ror x14, x14, #49
	ldr x15, [x16, #120]
	ror x15, x15, #60
	ldr x19, [x16, #128]
	ldr x20, [x16, #136]
	ror x20, x20, #41
	ldr x21, [x16, #144]
	ror x21, x21, #56
	ldr x22, [x16, #152]
	ror x22, x22, #23
	ldr x23, [x16, #160]
	ror x23, x23, #31
	ldr x24, [x16, #168]
	ror x24, x24, #19
	ldr x25, [x16, #176]
	ror x25, x25, #21
	ldr x26, [x16, #184]
	ror x26, x26, #31
	ldr x27, [x16, #192]
	ror x27, x27, #19
	umov x28, v30.d[0]
	bl vg_keccak_f1600_lanes
	umov x16, v29.d[0]
	str x0, [x16, #0]
	ror x1, x1, #46
	str x1, [x16, #8]
	ror x2, x2, #31
	str x2, [x16, #16]
	str x3, [x16, #24]
	ror x4, x4, #31
	str x4, [x16, #32]
	ror x5, x5, #36
	str x5, [x16, #40]
	ror x6, x6, #26
	str x6, [x16, #48]
	ror x7, x7, #46
	str x7, [x16, #56]
	ror x8, x8, #36
	str x8, [x16, #64]
	ror x9, x9, #46
	str x9, [x16, #72]
	ror x10, x10, #8
	str x10, [x16, #80]
	ror x11, x11, #33
	str x11, [x16, #88]
	ror x12, x12, #15
	str x12, [x16, #96]
	ror x13, x13, #33
	str x13, [x16, #104]
	ror x14, x14, #15
	str x14, [x16, #112]
	ror x15, x15, #4
	str x15, [x16, #120]
	str x19, [x16, #128]
	ror x20, x20, #23
	str x20, [x16, #136]
	ror x21, x21, #8
	str x21, [x16, #144]
	ror x22, x22, #41
	str x22, [x16, #152]
	ror x23, x23, #33
	str x23, [x16, #160]
	ror x24, x24, #45
	str x24, [x16, #168]
	ror x25, x25, #43
	str x25, [x16, #176]
	ror x26, x26, #33
	str x26, [x16, #184]
	ror x27, x27, #45
	str x27, [x16, #192]
	umov x19, v16.d[0]
	umov x20, v17.d[0]
	umov x21, v18.d[0]
	umov x22, v19.d[0]
	umov x23, v20.d[0]
	umov x24, v21.d[0]
	umov x25, v22.d[0]
	umov x26, v23.d[0]
	umov x27, v24.d[0]
	umov x28, v25.d[0]
	umov x30, v26.d[0]
	ret
	.p2align 6







.globl vg_keccak_f1600_lanes
.globl _vg_keccak_f1600_lanes
.p2align 6
vg_keccak_f1600_lanes:
_vg_keccak_f1600_lanes:
	dup v27.2d, x30
	adr x16, LVG_KECCAK_RC
	dup v28.2d, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #0]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #8]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #16]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #24]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #32]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #40]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #48]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #56]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #64]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #72]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #80]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #88]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #96]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #104]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #112]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #120]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #128]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #136]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #144]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #152]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #160]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #168]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	eor x16, x16, x19, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x5, ror #36
	eor x17, x17, x10, ror #8
	eor x17, x17, x15, ror #4
	eor x17, x17, x23, ror #33
	eor x30, x2, x7, ror #15
	eor x30, x30, x12, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x25, ror #12
	str x1, [x28, #0]
	eor x1, x3, x8, ror #36
	eor x1, x1, x13, ror #33
	eor x1, x1, x21, ror #8
	eor x1, x1, x26, ror #33
	str x11, [x28, #8]
	eor x11, x4, x9, ror #15
	eor x11, x11, x14, ror #48
	eor x11, x11, x22, ror #10
	eor x11, x11, x27, ror #14
	str x24, [x28, #16]
	eor x24, x11, x16, ror #14
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x11, ror #63
	eor x0, x0, x24, ror #31
	eor x5, x5, x24, ror #59
	eor x10, x10, x24, ror #23
	eor x15, x15, x24, ror #27
	eor x23, x23, x24, ror #62
	eor x2, x2, x16, ror #15
	eor x7, x7, x16
	eor x12, x12, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x25, x25, x16, ror #3
	eor x3, x3, x30, ror #31
	eor x8, x8, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x21, x21, x30, ror #23
	eor x26, x26, x30, ror #62
	eor x4, x4, x1, ror #33
	eor x9, x9, x1, ror #18
	eor x14, x14, x1, ror #49
	eor x22, x22, x1, ror #23
	eor x27, x27, x1, ror #19
	eor x11, x6, x17, ror #38
	bic x24, x21, x12, ror #49
	bic x16, x27, x21, ror #20
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x12, x11, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x11, x19, x17
	bic x24, x3, x25, ror #10
	bic x16, x9, x3, ror #10
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	ldr x11, [x28, #0]
	eor x11, x11, x17, ror #18
	bic x24, x13, x7, ror #32
	bic x16, x22, x13, ror #39
	bic x1, x23, x22, ror #18
	eor x1, x1, x13, ror #57
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	eor x7, x24, x11, ror #37
	eor x23, x23, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x26, x20, ror #31
	bic x30, x4, x26, ror #37
	bic x11, x5, x4, ror #4
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x5, x5, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x8, x2, ror #52
	bic x17, x14, x8, ror #5
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	eor x8, x8, x14, ror #61
	eor x14, x2, x17, ror #7
	bic x17, x2, x16, ror #10
	eor x2, x30, x16, ror #62
	eor x15, x17, x15, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #176]
	eor x0, x0, x16
	eor x16, x12, x3, ror #44
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x16, x16, x24, ror #63
	eor x17, x0, x19, ror #36
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x30, x27, x10, ror #15
	eor x30, x30, x1, ror #48
	eor x30, x30, x20, ror #56
	eor x30, x30, x8, ror #12
	str x12, [x28, #0]
	eor x12, x6, x25, ror #36
	eor x12, x12, x13, ror #33
	eor x12, x12, x4, ror #8
	eor x12, x12, x15, ror #33
	str x22, [x28, #8]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x22, x22, x2, ror #14
	str x24, [x28, #16]
	eor x24, x22, x16, ror #14
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	eor x17, x17, x30, ror #30
	eor x30, x30, x22, ror #63
	eor x0, x0, x24, ror #31
	eor x19, x19, x24, ror #59
	eor x7, x7, x24, ror #23
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x20, x20, x16, ror #23
	eor x8, x8, x16, ror #3
	eor x6, x6, x30, ror #31
	eor x25, x25, x30, ror #59
	eor x13, x13, x30, ror #62
	eor x4, x4, x30, ror #23
	eor x15, x15, x30, ror #62
	eor x21, x21, x12, ror #33
	eor x9, x9, x12, ror #18
	eor x23, x23, x12, ror #49
	eor x11, x11, x12, ror #23
	eor x2, x2, x12, ror #19
	eor x22, x3, x17, ror #38
	bic x24, x4, x1, ror #49
	bic x16, x2, x4, ror #20
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x1, x22, x24, ror #5
	eor x0, x0, x16, ror #36
	eor x22, x5, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x5, x7, x9, ror #21
	eor x5, x6, x5, ror #33
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	eor x7, x16, x7, ror #23
	ldr x22, [x28, #0]
	eor x22, x22, x17, ror #18
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	bic x12, x14, x11, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	eor x14, x14, x16, ror #25
	ldr x24, [x28, #8]
	eor x24, x24, x17, ror #31
	bic x16, x15, x20, ror #31
	bic x30, x21, x15, ror #37
	bic x22, x19, x21, ror #4
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x30, ror #60
	bic x30, x20, x24, ror #15
	eor x20, x24, x16, ror #18
	eor x19, x19, x30, ror #8
	ldr x16, [x28, #16]
	eor x16, x16, x17, ror #19
	bic x30, x25, x27, ror #52
	bic x17, x23, x25, ror #5
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	eor x23, x27, x17, ror #7
	bic x17, x27, x16, ror #10
	eor x27, x30, x16, ror #62
	eor x26, x17, x26, ror #58
	umov x16, v28.d[0]
	ldr x16, [x16, #184]
	eor x0, x0, x16
	umov x30, v27.d[0]
	ret
	.p2align 6







.globl vg_mldsa_rej_ntt_poly4_sha3
.globl _vg_mldsa_rej_ntt_poly4_sha3
.p2align 6
vg_mldsa_rej_ntt_poly4_sha3:
_vg_mldsa_rej_ntt_poly4_sha3:
	str x19, [x2, #7968]
	str x20, [x2, #7976]
	str x21, [x2, #7984]
	str x22, [x2, #7992]
	str x23, [x2, #8000]
	str x24, [x2, #8008]
	str x25, [x2, #8016]
	str x26, [x2, #8024]
	str x27, [x2, #8032]
	str x28, [x2, #8040]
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
	add x2, x19, #400
	add x3, x20, #68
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
	str x4, [x19, #7920]
	str x4, [x19, #7928]
	add x22, x19, #0
	add x23, x19, #400
	add x24, x19, #840
	add x25, x19, #1848
	add x26, x19, #2856
	add x27, x19, #3864
	movz x28, #5, lsl #0
	ldr q0, [x22, #0]
	ldr q1, [x22, #16]
	ldr q2, [x22, #32]
	ldr q3, [x22, #48]
	ldr q4, [x22, #64]
	ldr q5, [x22, #80]
	ldr q6, [x22, #96]
	ldr q7, [x22, #112]
	ldr q8, [x22, #128]
	ldr q9, [x22, #144]
	ldr q10, [x22, #160]
	ldr q11, [x22, #176]
	ldr q12, [x22, #192]
	ldr q13, [x22, #208]
	ldr q14, [x22, #224]
	ldr q15, [x22, #240]
	ldr q16, [x22, #256]
	ldr q17, [x22, #272]
	ldr q18, [x22, #288]
	ldr q19, [x22, #304]
	ldr q20, [x22, #320]
	ldr q21, [x22, #336]
	ldr q22, [x22, #352]
	ldr q23, [x22, #368]
	ldr q24, [x22, #384]
	movz x28, #5, lsl #0
	add x15, x19, #3648
	add x15, x15, #3648
	adr x16, LVG_KECCAK_RC_PAIRS
	ldr q31, [x16, #0]
	str q31, [x15, #0]
	ldr q31, [x16, #16]
	str q31, [x15, #16]
	ldr q31, [x16, #32]
	str q31, [x15, #32]
	ldr q31, [x16, #48]
	str q31, [x15, #48]
	ldr q31, [x16, #64]
	str q31, [x15, #64]
	ldr q31, [x16, #80]
	str q31, [x15, #80]
	ldr q31, [x16, #96]
	str q31, [x15, #96]
	ldr q31, [x16, #112]
	str q31, [x15, #112]
	ldr q31, [x16, #128]
	str q31, [x15, #128]
	ldr q31, [x16, #144]
	str q31, [x15, #144]
	ldr q31, [x16, #160]
	str q31, [x15, #160]
	ldr q31, [x16, #176]
	str q31, [x15, #176]
	ldr q31, [x16, #192]
	str q31, [x15, #192]
	ldr q31, [x16, #208]
	str q31, [x15, #208]
	ldr q31, [x16, #224]
	str q31, [x15, #224]
	ldr q31, [x16, #240]
	str q31, [x15, #240]
	ldr q31, [x16, #256]
	str q31, [x15, #256]
	ldr q31, [x16, #272]
	str q31, [x15, #272]
	ldr q31, [x16, #288]
	str q31, [x15, #288]
	ldr q31, [x16, #304]
	str q31, [x15, #304]
	ldr q31, [x16, #320]
	str q31, [x15, #320]
	ldr q31, [x16, #336]
	str q31, [x15, #336]
	ldr q31, [x16, #352]
	str q31, [x15, #352]
	ldr q31, [x16, #368]
	str q31, [x15, #368]
20:
	add x16, x15, #0
	movz x17, #12, lsl #0
21:
	eor3 v25.16b, v0.16b, v5.16b, v10.16b
	eor3 v25.16b, v25.16b, v15.16b, v20.16b
	eor3 v26.16b, v1.16b, v6.16b, v11.16b
	eor3 v26.16b, v26.16b, v16.16b, v21.16b
	eor3 v27.16b, v2.16b, v7.16b, v12.16b
	eor3 v27.16b, v27.16b, v17.16b, v22.16b
	eor3 v28.16b, v3.16b, v8.16b, v13.16b
	eor3 v28.16b, v28.16b, v18.16b, v23.16b
	eor3 v29.16b, v4.16b, v9.16b, v14.16b
	eor3 v29.16b, v29.16b, v19.16b, v24.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	eor v0.16b, v0.16b, v30.16b
	xar v5.2d, v5.2d, v30.2d, #28
	xar v10.2d, v10.2d, v30.2d, #61
	xar v15.2d, v15.2d, v30.2d, #23
	xar v20.2d, v20.2d, v30.2d, #46
	xar v2.2d, v2.2d, v26.2d, #2
	xar v7.2d, v7.2d, v26.2d, #58
	xar v12.2d, v12.2d, v26.2d, #21
	xar v17.2d, v17.2d, v26.2d, #49
	xar v22.2d, v22.2d, v26.2d, #3
	xar v4.2d, v4.2d, v28.2d, #37
	xar v9.2d, v9.2d, v28.2d, #44
	xar v14.2d, v14.2d, v28.2d, #25
	xar v19.2d, v19.2d, v28.2d, #56
	xar v24.2d, v24.2d, v28.2d, #50
	xar v29.2d, v6.2d, v25.2d, #20
	xar v31.2d, v18.2d, v27.2d, #43
	bcax v6.16b, v31.16b, v0.16b, v24.16b
	bcax v18.16b, v24.16b, v29.16b, v0.16b
	bcax v24.16b, v12.16b, v24.16b, v31.16b
	bcax v0.16b, v0.16b, v12.16b, v29.16b
	bcax v12.16b, v29.16b, v31.16b, v12.16b
	xar v29.2d, v16.2d, v25.2d, #19
	xar v31.2d, v3.2d, v27.2d, #36
	bcax v16.16b, v31.16b, v10.16b, v9.16b
	bcax v3.16b, v9.16b, v29.16b, v10.16b
	bcax v9.16b, v22.16b, v9.16b, v31.16b
	bcax v10.16b, v10.16b, v22.16b, v29.16b
	bcax v22.16b, v29.16b, v31.16b, v22.16b
	xar v29.2d, v1.2d, v25.2d, #63
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v1.16b, v31.16b, v20.16b, v19.16b
	bcax v13.16b, v19.16b, v29.16b, v20.16b
	bcax v19.16b, v7.16b, v19.16b, v31.16b
	bcax v20.16b, v20.16b, v7.16b, v29.16b
	bcax v7.16b, v29.16b, v31.16b, v7.16b
	xar v29.2d, v11.2d, v25.2d, #54
	xar v31.2d, v23.2d, v27.2d, #8
	bcax v11.16b, v31.16b, v5.16b, v4.16b
	bcax v23.16b, v4.16b, v29.16b, v5.16b
	bcax v4.16b, v17.16b, v4.16b, v31.16b
	bcax v5.16b, v5.16b, v17.16b, v29.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v8.2d, v27.2d, #9
	bcax v21.16b, v31.16b, v15.16b, v14.16b
	bcax v8.16b, v14.16b, v29.16b, v15.16b
	bcax v14.16b, v2.16b, v14.16b, v31.16b
	bcax v15.16b, v15.16b, v2.16b, v29.16b
	bcax v2.16b, v29.16b, v31.16b, v2.16b
	ldr q31, [x16, #0]
	eor v0.16b, v0.16b, v31.16b
	eor3 v25.16b, v0.16b, v16.16b, v7.16b
	eor3 v25.16b, v25.16b, v23.16b, v14.16b
	eor3 v26.16b, v12.16b, v3.16b, v19.16b
	eor3 v26.16b, v26.16b, v5.16b, v21.16b
	eor3 v27.16b, v24.16b, v10.16b, v1.16b
	eor3 v27.16b, v27.16b, v17.16b, v8.16b
	eor3 v28.16b, v6.16b, v22.16b, v13.16b
	eor3 v28.16b, v28.16b, v4.16b, v15.16b
	eor3 v29.16b, v18.16b, v9.16b, v20.16b
	eor3 v29.16b, v29.16b, v11.16b, v2.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	eor v0.16b, v0.16b, v30.16b
	xar v16.2d, v16.2d, v30.2d, #28
	xar v7.2d, v7.2d, v30.2d, #61
	xar v23.2d, v23.2d, v30.2d, #23
	xar v14.2d, v14.2d, v30.2d, #46
	xar v24.2d, v24.2d, v26.2d, #2
	xar v10.2d, v10.2d, v26.2d, #58
	xar v1.2d, v1.2d, v26.2d, #21
	xar v17.2d, v17.2d, v26.2d, #49
	xar v8.2d, v8.2d, v26.2d, #3
	xar v18.2d, v18.2d, v28.2d, #37
	xar v9.2d, v9.2d, v28.2d, #44
	xar v20.2d, v20.2d, v28.2d, #25
	xar v11.2d, v11.2d, v28.2d, #56
	xar v2.2d, v2.2d, v28.2d, #50
	xar v29.2d, v3.2d, v25.2d, #20
	xar v31.2d, v4.2d, v27.2d, #43
	bcax v3.16b, v31.16b, v0.16b, v2.16b
	bcax v4.16b, v2.16b, v29.16b, v0.16b
	bcax v2.16b, v1.16b, v2.16b, v31.16b
	bcax v0.16b, v0.16b, v1.16b, v29.16b
	bcax v1.16b, v29.16b, v31.16b, v1.16b
	xar v29.2d, v5.2d, v25.2d, #19
	xar v31.2d, v6.2d, v27.2d, #36
	bcax v5.16b, v31.16b, v7.16b, v9.16b
	bcax v6.16b, v9.16b, v29.16b, v7.16b
	bcax v9.16b, v8.16b, v9.16b, v31.16b
	bcax v7.16b, v7.16b, v8.16b, v29.16b
	bcax v8.16b, v29.16b, v31.16b, v8.16b
	xar v29.2d, v12.2d, v25.2d, #63
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v12.16b, v31.16b, v14.16b, v11.16b
	bcax v13.16b, v11.16b, v29.16b, v14.16b
	bcax v11.16b, v10.16b, v11.16b, v31.16b
	bcax v14.16b, v14.16b, v10.16b, v29.16b
	bcax v10.16b, v29.16b, v31.16b, v10.16b
	xar v29.2d, v19.2d, v25.2d, #54
	xar v31.2d, v15.2d, v27.2d, #8
	bcax v19.16b, v31.16b, v16.16b, v18.16b
	bcax v15.16b, v18.16b, v29.16b, v16.16b
	bcax v18.16b, v17.16b, v18.16b, v31.16b
	bcax v16.16b, v16.16b, v17.16b, v29.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v22.2d, v27.2d, #9
	bcax v21.16b, v31.16b, v23.16b, v20.16b
	bcax v22.16b, v20.16b, v29.16b, v23.16b
	bcax v20.16b, v24.16b, v20.16b, v31.16b
	bcax v23.16b, v23.16b, v24.16b, v29.16b
	bcax v24.16b, v29.16b, v31.16b, v24.16b
	ldr q31, [x16, #16]
	eor v0.16b, v0.16b, v31.16b
	add x16, x16, #32
	sub x17, x17, #1
	cbnz x17, 21b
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
	add x25, x25, #168
	sub x28, x28, #1
	cbnz x28, 20b
	str q0, [x22, #0]
	str q1, [x22, #16]
	str q2, [x22, #32]
	str q3, [x22, #48]
	str q4, [x22, #64]
	str q5, [x22, #80]
	str q6, [x22, #96]
	str q7, [x22, #112]
	str q8, [x22, #128]
	str q9, [x22, #144]
	str q10, [x22, #160]
	str q11, [x22, #176]
	str q12, [x22, #192]
	str q13, [x22, #208]
	str q14, [x22, #224]
	str q15, [x22, #240]
	str q16, [x22, #256]
	str q17, [x22, #272]
	str q18, [x22, #288]
	str q19, [x22, #304]
	str q20, [x22, #320]
	str q21, [x22, #336]
	str q22, [x22, #352]
	str q23, [x22, #368]
	str q24, [x22, #384]
	ldr q0, [x23, #0]
	ldr q1, [x23, #16]
	ldr q2, [x23, #32]
	ldr q3, [x23, #48]
	ldr q4, [x23, #64]
	ldr q5, [x23, #80]
	ldr q6, [x23, #96]
	ldr q7, [x23, #112]
	ldr q8, [x23, #128]
	ldr q9, [x23, #144]
	ldr q10, [x23, #160]
	ldr q11, [x23, #176]
	ldr q12, [x23, #192]
	ldr q13, [x23, #208]
	ldr q14, [x23, #224]
	ldr q15, [x23, #240]
	ldr q16, [x23, #256]
	ldr q17, [x23, #272]
	ldr q18, [x23, #288]
	ldr q19, [x23, #304]
	ldr q20, [x23, #320]
	ldr q21, [x23, #336]
	ldr q22, [x23, #352]
	ldr q23, [x23, #368]
	ldr q24, [x23, #384]
	movz x28, #5, lsl #0
	add x15, x19, #3648
	add x15, x15, #3648
	adr x16, LVG_KECCAK_RC_PAIRS
	ldr q31, [x16, #0]
	str q31, [x15, #0]
	ldr q31, [x16, #16]
	str q31, [x15, #16]
	ldr q31, [x16, #32]
	str q31, [x15, #32]
	ldr q31, [x16, #48]
	str q31, [x15, #48]
	ldr q31, [x16, #64]
	str q31, [x15, #64]
	ldr q31, [x16, #80]
	str q31, [x15, #80]
	ldr q31, [x16, #96]
	str q31, [x15, #96]
	ldr q31, [x16, #112]
	str q31, [x15, #112]
	ldr q31, [x16, #128]
	str q31, [x15, #128]
	ldr q31, [x16, #144]
	str q31, [x15, #144]
	ldr q31, [x16, #160]
	str q31, [x15, #160]
	ldr q31, [x16, #176]
	str q31, [x15, #176]
	ldr q31, [x16, #192]
	str q31, [x15, #192]
	ldr q31, [x16, #208]
	str q31, [x15, #208]
	ldr q31, [x16, #224]
	str q31, [x15, #224]
	ldr q31, [x16, #240]
	str q31, [x15, #240]
	ldr q31, [x16, #256]
	str q31, [x15, #256]
	ldr q31, [x16, #272]
	str q31, [x15, #272]
	ldr q31, [x16, #288]
	str q31, [x15, #288]
	ldr q31, [x16, #304]
	str q31, [x15, #304]
	ldr q31, [x16, #320]
	str q31, [x15, #320]
	ldr q31, [x16, #336]
	str q31, [x15, #336]
	ldr q31, [x16, #352]
	str q31, [x15, #352]
	ldr q31, [x16, #368]
	str q31, [x15, #368]
22:
	add x16, x15, #0
	movz x17, #12, lsl #0
23:
	eor3 v25.16b, v0.16b, v5.16b, v10.16b
	eor3 v25.16b, v25.16b, v15.16b, v20.16b
	eor3 v26.16b, v1.16b, v6.16b, v11.16b
	eor3 v26.16b, v26.16b, v16.16b, v21.16b
	eor3 v27.16b, v2.16b, v7.16b, v12.16b
	eor3 v27.16b, v27.16b, v17.16b, v22.16b
	eor3 v28.16b, v3.16b, v8.16b, v13.16b
	eor3 v28.16b, v28.16b, v18.16b, v23.16b
	eor3 v29.16b, v4.16b, v9.16b, v14.16b
	eor3 v29.16b, v29.16b, v19.16b, v24.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	eor v0.16b, v0.16b, v30.16b
	xar v5.2d, v5.2d, v30.2d, #28
	xar v10.2d, v10.2d, v30.2d, #61
	xar v15.2d, v15.2d, v30.2d, #23
	xar v20.2d, v20.2d, v30.2d, #46
	xar v2.2d, v2.2d, v26.2d, #2
	xar v7.2d, v7.2d, v26.2d, #58
	xar v12.2d, v12.2d, v26.2d, #21
	xar v17.2d, v17.2d, v26.2d, #49
	xar v22.2d, v22.2d, v26.2d, #3
	xar v4.2d, v4.2d, v28.2d, #37
	xar v9.2d, v9.2d, v28.2d, #44
	xar v14.2d, v14.2d, v28.2d, #25
	xar v19.2d, v19.2d, v28.2d, #56
	xar v24.2d, v24.2d, v28.2d, #50
	xar v29.2d, v6.2d, v25.2d, #20
	xar v31.2d, v18.2d, v27.2d, #43
	bcax v6.16b, v31.16b, v0.16b, v24.16b
	bcax v18.16b, v24.16b, v29.16b, v0.16b
	bcax v24.16b, v12.16b, v24.16b, v31.16b
	bcax v0.16b, v0.16b, v12.16b, v29.16b
	bcax v12.16b, v29.16b, v31.16b, v12.16b
	xar v29.2d, v16.2d, v25.2d, #19
	xar v31.2d, v3.2d, v27.2d, #36
	bcax v16.16b, v31.16b, v10.16b, v9.16b
	bcax v3.16b, v9.16b, v29.16b, v10.16b
	bcax v9.16b, v22.16b, v9.16b, v31.16b
	bcax v10.16b, v10.16b, v22.16b, v29.16b
	bcax v22.16b, v29.16b, v31.16b, v22.16b
	xar v29.2d, v1.2d, v25.2d, #63
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v1.16b, v31.16b, v20.16b, v19.16b
	bcax v13.16b, v19.16b, v29.16b, v20.16b
	bcax v19.16b, v7.16b, v19.16b, v31.16b
	bcax v20.16b, v20.16b, v7.16b, v29.16b
	bcax v7.16b, v29.16b, v31.16b, v7.16b
	xar v29.2d, v11.2d, v25.2d, #54
	xar v31.2d, v23.2d, v27.2d, #8
	bcax v11.16b, v31.16b, v5.16b, v4.16b
	bcax v23.16b, v4.16b, v29.16b, v5.16b
	bcax v4.16b, v17.16b, v4.16b, v31.16b
	bcax v5.16b, v5.16b, v17.16b, v29.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v8.2d, v27.2d, #9
	bcax v21.16b, v31.16b, v15.16b, v14.16b
	bcax v8.16b, v14.16b, v29.16b, v15.16b
	bcax v14.16b, v2.16b, v14.16b, v31.16b
	bcax v15.16b, v15.16b, v2.16b, v29.16b
	bcax v2.16b, v29.16b, v31.16b, v2.16b
	ldr q31, [x16, #0]
	eor v0.16b, v0.16b, v31.16b
	eor3 v25.16b, v0.16b, v16.16b, v7.16b
	eor3 v25.16b, v25.16b, v23.16b, v14.16b
	eor3 v26.16b, v12.16b, v3.16b, v19.16b
	eor3 v26.16b, v26.16b, v5.16b, v21.16b
	eor3 v27.16b, v24.16b, v10.16b, v1.16b
	eor3 v27.16b, v27.16b, v17.16b, v8.16b
	eor3 v28.16b, v6.16b, v22.16b, v13.16b
	eor3 v28.16b, v28.16b, v4.16b, v15.16b
	eor3 v29.16b, v18.16b, v9.16b, v20.16b
	eor3 v29.16b, v29.16b, v11.16b, v2.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	eor v0.16b, v0.16b, v30.16b
	xar v16.2d, v16.2d, v30.2d, #28
	xar v7.2d, v7.2d, v30.2d, #61
	xar v23.2d, v23.2d, v30.2d, #23
	xar v14.2d, v14.2d, v30.2d, #46
	xar v24.2d, v24.2d, v26.2d, #2
	xar v10.2d, v10.2d, v26.2d, #58
	xar v1.2d, v1.2d, v26.2d, #21
	xar v17.2d, v17.2d, v26.2d, #49
	xar v8.2d, v8.2d, v26.2d, #3
	xar v18.2d, v18.2d, v28.2d, #37
	xar v9.2d, v9.2d, v28.2d, #44
	xar v20.2d, v20.2d, v28.2d, #25
	xar v11.2d, v11.2d, v28.2d, #56
	xar v2.2d, v2.2d, v28.2d, #50
	xar v29.2d, v3.2d, v25.2d, #20
	xar v31.2d, v4.2d, v27.2d, #43
	bcax v3.16b, v31.16b, v0.16b, v2.16b
	bcax v4.16b, v2.16b, v29.16b, v0.16b
	bcax v2.16b, v1.16b, v2.16b, v31.16b
	bcax v0.16b, v0.16b, v1.16b, v29.16b
	bcax v1.16b, v29.16b, v31.16b, v1.16b
	xar v29.2d, v5.2d, v25.2d, #19
	xar v31.2d, v6.2d, v27.2d, #36
	bcax v5.16b, v31.16b, v7.16b, v9.16b
	bcax v6.16b, v9.16b, v29.16b, v7.16b
	bcax v9.16b, v8.16b, v9.16b, v31.16b
	bcax v7.16b, v7.16b, v8.16b, v29.16b
	bcax v8.16b, v29.16b, v31.16b, v8.16b
	xar v29.2d, v12.2d, v25.2d, #63
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v12.16b, v31.16b, v14.16b, v11.16b
	bcax v13.16b, v11.16b, v29.16b, v14.16b
	bcax v11.16b, v10.16b, v11.16b, v31.16b
	bcax v14.16b, v14.16b, v10.16b, v29.16b
	bcax v10.16b, v29.16b, v31.16b, v10.16b
	xar v29.2d, v19.2d, v25.2d, #54
	xar v31.2d, v15.2d, v27.2d, #8
	bcax v19.16b, v31.16b, v16.16b, v18.16b
	bcax v15.16b, v18.16b, v29.16b, v16.16b
	bcax v18.16b, v17.16b, v18.16b, v31.16b
	bcax v16.16b, v16.16b, v17.16b, v29.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v22.2d, v27.2d, #9
	bcax v21.16b, v31.16b, v23.16b, v20.16b
	bcax v22.16b, v20.16b, v29.16b, v23.16b
	bcax v20.16b, v24.16b, v20.16b, v31.16b
	bcax v23.16b, v23.16b, v24.16b, v29.16b
	bcax v24.16b, v29.16b, v31.16b, v24.16b
	ldr q31, [x16, #16]
	eor v0.16b, v0.16b, v31.16b
	add x16, x16, #32
	sub x17, x17, #1
	cbnz x17, 23b
	trn1 v26.2d, v0.2d, v1.2d
	trn2 v27.2d, v0.2d, v1.2d
	str q26, [x26, #0]
	str q27, [x27, #0]
	trn1 v26.2d, v2.2d, v3.2d
	trn2 v27.2d, v2.2d, v3.2d
	str q26, [x26, #16]
	str q27, [x27, #16]
	trn1 v26.2d, v4.2d, v5.2d
	trn2 v27.2d, v4.2d, v5.2d
	str q26, [x26, #32]
	str q27, [x27, #32]
	trn1 v26.2d, v6.2d, v7.2d
	trn2 v27.2d, v6.2d, v7.2d
	str q26, [x26, #48]
	str q27, [x27, #48]
	trn1 v26.2d, v8.2d, v9.2d
	trn2 v27.2d, v8.2d, v9.2d
	str q26, [x26, #64]
	str q27, [x27, #64]
	trn1 v26.2d, v10.2d, v11.2d
	trn2 v27.2d, v10.2d, v11.2d
	str q26, [x26, #80]
	str q27, [x27, #80]
	trn1 v26.2d, v12.2d, v13.2d
	trn2 v27.2d, v12.2d, v13.2d
	str q26, [x26, #96]
	str q27, [x27, #96]
	trn1 v26.2d, v14.2d, v15.2d
	trn2 v27.2d, v14.2d, v15.2d
	str q26, [x26, #112]
	str q27, [x27, #112]
	trn1 v26.2d, v16.2d, v17.2d
	trn2 v27.2d, v16.2d, v17.2d
	str q26, [x26, #128]
	str q27, [x27, #128]
	trn1 v26.2d, v18.2d, v19.2d
	trn2 v27.2d, v18.2d, v19.2d
	str q26, [x26, #144]
	str q27, [x27, #144]
	umov x6, v20.d[0]
	umov x7, v20.d[1]
	str x6, [x26, #160]
	str x7, [x27, #160]
	add x26, x26, #168
	add x27, x27, #168
	sub x28, x28, #1
	cbnz x28, 22b
	str q0, [x23, #0]
	str q1, [x23, #16]
	str q2, [x23, #32]
	str q3, [x23, #48]
	str q4, [x23, #64]
	str q5, [x23, #80]
	str q6, [x23, #96]
	str q7, [x23, #112]
	str q8, [x23, #128]
	str q9, [x23, #144]
	str q10, [x23, #160]
	str q11, [x23, #176]
	str q12, [x23, #192]
	str q13, [x23, #208]
	str q14, [x23, #224]
	str q15, [x23, #240]
	str q16, [x23, #256]
	str q17, [x23, #272]
	str q18, [x23, #288]
	str q19, [x23, #304]
	str q20, [x23, #320]
	str q21, [x23, #336]
	str q22, [x23, #352]
	str q23, [x23, #368]
	str q24, [x23, #384]
	add x24, x19, #840
	add x25, x21, #0
	add x26, x19, #3952
	add x26, x26, #3952
	movz x27, #4, lsl #0
24:
	add x2, x24, #0
	add x3, x25, #0
	ldr x4, [x26, #0]
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	movz x5, #168, lsl #0
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	movz x10, #127, lsl #0
	add x1, x30, #0
	bl vg_mldsa_rej_ntt_parse
	add x30, x1, #0
	str x4, [x26, #0]
	add x24, x24, #1008
	add x25, x25, #1024
	add x26, x26, #8
	sub x27, x27, #1
	cbnz x27, 24b
	add x24, x19, #1344
	add x25, x21, #0
	add x26, x19, #3952
	add x26, x26, #3952
	movz x27, #4, lsl #0
25:
	add x2, x24, #0
	add x3, x25, #0
	ldr x4, [x26, #0]
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	movz x5, #112, lsl #0
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	movz x10, #127, lsl #0
	add x1, x30, #0
	bl vg_mldsa_rej_ntt_parse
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
	ldr x6, [x19, #7920]
	orr x27, x27, x6
	ldr x6, [x19, #7928]
	orr x27, x27, x6
	cbz x27, 26f
	add x22, x19, #0
	add x23, x19, #400
	add x24, x19, #840
	add x25, x19, #1848
	add x26, x19, #2856
	add x27, x19, #3864
	add x24, x24, #840
	add x25, x25, #840
	add x26, x26, #840
	add x27, x27, #840
	movz x28, #1, lsl #0
27:
	add x1, x19, #2440
	add x1, x1, #2440
	str x30, [x1, #128]
	add x0, x22, #0
	bl vg_keccak_f1600_x2_sha3
	ldr x30, [x19, #5008]
	ldr q0, [x22, #0]
	ldr q1, [x22, #16]
	ldr q2, [x22, #32]
	ldr q3, [x22, #48]
	ldr q4, [x22, #64]
	ldr q5, [x22, #80]
	ldr q6, [x22, #96]
	ldr q7, [x22, #112]
	ldr q8, [x22, #128]
	ldr q9, [x22, #144]
	ldr q10, [x22, #160]
	ldr q11, [x22, #176]
	ldr q12, [x22, #192]
	ldr q13, [x22, #208]
	ldr q14, [x22, #224]
	ldr q15, [x22, #240]
	ldr q16, [x22, #256]
	ldr q17, [x22, #272]
	ldr q18, [x22, #288]
	ldr q19, [x22, #304]
	ldr q20, [x22, #320]
	ldr q21, [x22, #336]
	ldr q22, [x22, #352]
	ldr q23, [x22, #368]
	ldr q24, [x22, #384]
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
	add x1, x19, #2440
	add x1, x1, #2440
	str x30, [x1, #128]
	add x0, x23, #0
	bl vg_keccak_f1600_x2_sha3
	ldr x30, [x19, #5008]
	ldr q0, [x23, #0]
	ldr q1, [x23, #16]
	ldr q2, [x23, #32]
	ldr q3, [x23, #48]
	ldr q4, [x23, #64]
	ldr q5, [x23, #80]
	ldr q6, [x23, #96]
	ldr q7, [x23, #112]
	ldr q8, [x23, #128]
	ldr q9, [x23, #144]
	ldr q10, [x23, #160]
	ldr q11, [x23, #176]
	ldr q12, [x23, #192]
	ldr q13, [x23, #208]
	ldr q14, [x23, #224]
	ldr q15, [x23, #240]
	ldr q16, [x23, #256]
	ldr q17, [x23, #272]
	ldr q18, [x23, #288]
	ldr q19, [x23, #304]
	ldr q20, [x23, #320]
	ldr q21, [x23, #336]
	ldr q22, [x23, #352]
	ldr q23, [x23, #368]
	ldr q24, [x23, #384]
	trn1 v26.2d, v0.2d, v1.2d
	trn2 v27.2d, v0.2d, v1.2d
	str q26, [x26, #0]
	str q27, [x27, #0]
	trn1 v26.2d, v2.2d, v3.2d
	trn2 v27.2d, v2.2d, v3.2d
	str q26, [x26, #16]
	str q27, [x27, #16]
	trn1 v26.2d, v4.2d, v5.2d
	trn2 v27.2d, v4.2d, v5.2d
	str q26, [x26, #32]
	str q27, [x27, #32]
	trn1 v26.2d, v6.2d, v7.2d
	trn2 v27.2d, v6.2d, v7.2d
	str q26, [x26, #48]
	str q27, [x27, #48]
	trn1 v26.2d, v8.2d, v9.2d
	trn2 v27.2d, v8.2d, v9.2d
	str q26, [x26, #64]
	str q27, [x27, #64]
	trn1 v26.2d, v10.2d, v11.2d
	trn2 v27.2d, v10.2d, v11.2d
	str q26, [x26, #80]
	str q27, [x27, #80]
	trn1 v26.2d, v12.2d, v13.2d
	trn2 v27.2d, v12.2d, v13.2d
	str q26, [x26, #96]
	str q27, [x27, #96]
	trn1 v26.2d, v14.2d, v15.2d
	trn2 v27.2d, v14.2d, v15.2d
	str q26, [x26, #112]
	str q27, [x27, #112]
	trn1 v26.2d, v16.2d, v17.2d
	trn2 v27.2d, v16.2d, v17.2d
	str q26, [x26, #128]
	str q27, [x27, #128]
	trn1 v26.2d, v18.2d, v19.2d
	trn2 v27.2d, v18.2d, v19.2d
	str q26, [x26, #144]
	str q27, [x27, #144]
	umov x6, v20.d[0]
	umov x7, v20.d[1]
	str x6, [x26, #160]
	str x7, [x27, #160]
	add x24, x24, #168
	add x25, x25, #168
	add x26, x26, #168
	add x27, x27, #168
	sub x28, x28, #1
	cbnz x28, 27b
	add x24, x19, #1680
	add x25, x21, #0
	add x26, x19, #3952
	add x26, x26, #3952
	movz x27, #4, lsl #0
28:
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
	bl vg_mldsa_rej_ntt_parse
	add x30, x1, #0
	str x4, [x26, #0]
	add x24, x24, #1008
	add x25, x25, #1024
	add x26, x26, #8
	sub x27, x27, #1
	cbnz x27, 28b
	ldr x27, [x19, #7904]
	ldr x6, [x19, #7912]
	orr x27, x27, x6
	ldr x6, [x19, #7920]
	orr x27, x27, x6
	ldr x6, [x19, #7928]
	orr x27, x27, x6
26:
	cbz x27, 29f
	ldr x4, [x19, #7904]
	cbz x4, 210f
	add x3, x21, #0
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	add x6, x19, #840
	add x6, x6, #1005
	ldr w6, [x6, #0]
	movz x7, #65535, lsl #0
	movk x7, #127, lsl #16
	and x6, x6, x7
	movz x7, #57345, lsl #0
	movk x7, #127, lsl #16
	sub x6, x6, x7
	lsr x6, x6, #63
	movz x7, #1, lsl #0
	sub x6, x7, x6
	sub x4, x4, x6
	lsl x6, x6, #2
	add x3, x3, x6
	movz x9, #0, lsl #0
	cbz x4, 211f
212:
	str w9, [x3, #0]
	add x3, x3, #4
	sub x4, x4, #1
	cbnz x4, 212b
211:
210:
	ldr x4, [x19, #7912]
	cbz x4, 213f
	add x3, x21, #1024
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	add x6, x19, #1848
	add x6, x6, #1005
	ldr w6, [x6, #0]
	movz x7, #65535, lsl #0
	movk x7, #127, lsl #16
	and x6, x6, x7
	movz x7, #57345, lsl #0
	movk x7, #127, lsl #16
	sub x6, x6, x7
	lsr x6, x6, #63
	movz x7, #1, lsl #0
	sub x6, x7, x6
	sub x4, x4, x6
	lsl x6, x6, #2
	add x3, x3, x6
	movz x9, #0, lsl #0
	cbz x4, 214f
215:
	str w9, [x3, #0]
	add x3, x3, #4
	sub x4, x4, #1
	cbnz x4, 215b
214:
213:
	ldr x4, [x19, #7920]
	cbz x4, 216f
	add x3, x21, #2048
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	add x6, x19, #2856
	add x6, x6, #1005
	ldr w6, [x6, #0]
	movz x7, #65535, lsl #0
	movk x7, #127, lsl #16
	and x6, x6, x7
	movz x7, #57345, lsl #0
	movk x7, #127, lsl #16
	sub x6, x6, x7
	lsr x6, x6, #63
	movz x7, #1, lsl #0
	sub x6, x7, x6
	sub x4, x4, x6
	lsl x6, x6, #2
	add x3, x3, x6
	movz x9, #0, lsl #0
	cbz x4, 217f
218:
	str w9, [x3, #0]
	add x3, x3, #4
	sub x4, x4, #1
	cbnz x4, 218b
217:
216:
	ldr x4, [x19, #7928]
	cbz x4, 219f
	add x3, x21, #3072
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	add x6, x19, #3864
	add x6, x6, #1005
	ldr w6, [x6, #0]
	movz x7, #65535, lsl #0
	movk x7, #127, lsl #16
	and x6, x6, x7
	movz x7, #57345, lsl #0
	movk x7, #127, lsl #16
	sub x6, x6, x7
	lsr x6, x6, #63
	movz x7, #1, lsl #0
	sub x6, x7, x6
	sub x4, x4, x6
	lsl x6, x6, #2
	add x3, x3, x6
	movz x9, #0, lsl #0
	cbz x4, 220f
221:
	str w9, [x3, #0]
	add x3, x3, #4
	sub x4, x4, #1
	cbnz x4, 221b
220:
219:
29:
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
	ldr x28, [x19, #8040]
	ldr x19, [x19, #7968]
	ret
	.p2align 6







.globl vg_mldsa_rej_ntt_parse
.globl _vg_mldsa_rej_ntt_parse
.p2align 6
vg_mldsa_rej_ntt_parse:
_vg_mldsa_rej_ntt_parse:
	movz x6, #256, lsl #0
	movk x6, #65282, lsl #16
	movk x6, #1027, lsl #32
	movk x6, #65285, lsl #48
	movz x7, #1798, lsl #0
	movk x7, #65288, lsl #16
	movk x7, #2569, lsl #32
	movk x7, #65291, lsl #48
	dup v3.2d, x6
	mov v3.d[1], x7
	movz x10, #65535, lsl #0
	movk x10, #127, lsl #16
	dup v4.4s, w10
	dup v5.4s, w9
	movz x12, #1, lsl #0
	movk x12, #1, lsl #32
	movz x17, #4, lsl #0
	movz x0, #0, lsl #0
	movz x17, #16, lsl #0
	subs x16, x4, x17
	csel x16, x5, x0, hs
	subs x16, x16, x17
	csel x16, x17, x0, hs
	cbz x16, 20f
21:
	dup v20.2d, x12
	add x6, x2, #0
	ldr q0, [x6, #0]
	tbl v16.16b, {v0.16b}, v3.16b
	and v16.16b, v16.16b, v4.16b
	sub v2.4s, v16.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	and v20.16b, v20.16b, v2.16b
	add x6, x2, #12
	ldr q0, [x6, #0]
	tbl v17.16b, {v0.16b}, v3.16b
	and v17.16b, v17.16b, v4.16b
	sub v2.4s, v17.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	and v20.16b, v20.16b, v2.16b
	add x6, x2, #24
	ldr q0, [x6, #0]
	tbl v18.16b, {v0.16b}, v3.16b
	and v18.16b, v18.16b, v4.16b
	sub v2.4s, v18.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	and v20.16b, v20.16b, v2.16b
	add x6, x2, #36
	ldr q0, [x6, #0]
	tbl v19.16b, {v0.16b}, v3.16b
	and v19.16b, v19.16b, v4.16b
	sub v2.4s, v19.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	and v20.16b, v20.16b, v2.16b
	umov x6, v20.d[0]
	umov x7, v20.d[1]
	and x6, x6, x7
	eor x6, x6, x12
	cbz x6, 22f
	umov w11, v16.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v16.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v16.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v16.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v17.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v17.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v17.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v17.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v18.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v18.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v18.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v18.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v19.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v19.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v19.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v19.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	b 23f
22:
	str q16, [x3, #0]
	str q17, [x3, #16]
	str q18, [x3, #32]
	str q19, [x3, #48]
	add x3, x3, #64
	sub x4, x4, #16
23:
	add x2, x2, #48
	sub x5, x5, #16
	subs x16, x4, x17
	csel x16, x5, x0, hs
	subs x16, x16, x17
	csel x16, x17, x0, hs
	cbnz x16, 21b
20:
	movz x6, #256, lsl #0
	movk x6, #65282, lsl #16
	movk x6, #1027, lsl #32
	movk x6, #65285, lsl #48
	movz x7, #1798, lsl #0
	movk x7, #65288, lsl #16
	movk x7, #2569, lsl #32
	movk x7, #65291, lsl #48
	dup v3.2d, x6
	mov v3.d[1], x7
	movz x10, #65535, lsl #0
	movk x10, #127, lsl #16
	dup v4.4s, w10
	dup v5.4s, w9
	movz x12, #1, lsl #0
	movk x12, #1, lsl #32
	movz x17, #4, lsl #0
	movz x0, #0, lsl #0
	subs x16, x4, x17
	csel x16, x5, x0, hs
	cbz x16, 24f
25:
	ldr q0, [x2, #0]
	tbl v1.16b, {v0.16b}, v3.16b
	and v1.16b, v1.16b, v4.16b
	sub v2.4s, v1.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	umov x6, v2.d[0]
	umov x7, v2.d[1]
	and x6, x6, x7
	eor x6, x6, x12
	cbz x6, 26f
	umov w11, v1.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v1.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v1.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v1.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	b 27f
26:
	str q1, [x3, #0]
	add x3, x3, #16
	sub x4, x4, #4
27:
	add x2, x2, #12
	sub x5, x5, #4
	subs x16, x4, x17
	csel x16, x5, x0, hs
	cbnz x16, 25b
24:
	mul x16, x4, x5
	cbz x16, 28f
29:
	ldr w11, [x2, #0]
	and x11, x11, x10
	add x2, x2, #3
	sub x5, x5, #1
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	mul x16, x4, x5
	cbnz x16, 29b
28:
	ret
	.p2align 6







.globl vg_keccak_absorb_blocks_sha3
.globl _vg_keccak_absorb_blocks_sha3
.p2align 6
vg_keccak_absorb_blocks_sha3:
_vg_keccak_absorb_blocks_sha3:
	str q8, [x4, #384]
	str q9, [x4, #400]
	str q10, [x4, #416]
	str q11, [x4, #432]
	str q12, [x4, #448]
	str q13, [x4, #464]
	str q14, [x4, #480]
	str q15, [x4, #496]
	adr x16, LVG_KECCAK_RC_PAIRS
	ldr q31, [x16, #0]
	str q31, [x4, #0]
	ldr q31, [x16, #16]
	str q31, [x4, #16]
	ldr q31, [x16, #32]
	str q31, [x4, #32]
	ldr q31, [x16, #48]
	str q31, [x4, #48]
	ldr q31, [x16, #64]
	str q31, [x4, #64]
	ldr q31, [x16, #80]
	str q31, [x4, #80]
	ldr q31, [x16, #96]
	str q31, [x4, #96]
	ldr q31, [x16, #112]
	str q31, [x4, #112]
	ldr q31, [x16, #128]
	str q31, [x4, #128]
	ldr q31, [x16, #144]
	str q31, [x4, #144]
	ldr q31, [x16, #160]
	str q31, [x4, #160]
	ldr q31, [x16, #176]
	str q31, [x4, #176]
	ldr q31, [x16, #192]
	str q31, [x4, #192]
	ldr q31, [x16, #208]
	str q31, [x4, #208]
	ldr q31, [x16, #224]
	str q31, [x4, #224]
	ldr q31, [x16, #240]
	str q31, [x4, #240]
	ldr q31, [x16, #256]
	str q31, [x4, #256]
	ldr q31, [x16, #272]
	str q31, [x4, #272]
	ldr q31, [x16, #288]
	str q31, [x4, #288]
	ldr q31, [x16, #304]
	str q31, [x4, #304]
	ldr q31, [x16, #320]
	str q31, [x4, #320]
	ldr q31, [x16, #336]
	str q31, [x4, #336]
	ldr q31, [x16, #352]
	str q31, [x4, #352]
	ldr q31, [x16, #368]
	str q31, [x4, #368]
	ldr q0, [x0, #0]
	ext v1.16b, v0.16b, v0.16b, #8
	ldr q2, [x0, #16]
	ext v3.16b, v2.16b, v2.16b, #8
	ldr q4, [x0, #32]
	ext v5.16b, v4.16b, v4.16b, #8
	ldr q6, [x0, #48]
	ext v7.16b, v6.16b, v6.16b, #8
	ldr q8, [x0, #64]
	ext v9.16b, v8.16b, v8.16b, #8
	ldr q10, [x0, #80]
	ext v11.16b, v10.16b, v10.16b, #8
	ldr q12, [x0, #96]
	ext v13.16b, v12.16b, v12.16b, #8
	ldr q14, [x0, #112]
	ext v15.16b, v14.16b, v14.16b, #8
	ldr q16, [x0, #128]
	ext v17.16b, v16.16b, v16.16b, #8
	ldr q18, [x0, #144]
	ext v19.16b, v18.16b, v18.16b, #8
	ldr q20, [x0, #160]
	ext v21.16b, v20.16b, v20.16b, #8
	ldr q22, [x0, #176]
	ext v23.16b, v22.16b, v22.16b, #8
	ldr x16, [x0, #192]
	dup v24.2d, x16
20:
	add x10, x2, #0
	ldr q25, [x10, #0]
	eor v0.16b, v0.16b, v25.16b
	ext v25.16b, v25.16b, v25.16b, #8
	eor v1.16b, v1.16b, v25.16b
	ldr q25, [x10, #16]
	eor v2.16b, v2.16b, v25.16b
	ext v25.16b, v25.16b, v25.16b, #8
	eor v3.16b, v3.16b, v25.16b
	ldr q25, [x10, #32]
	eor v4.16b, v4.16b, v25.16b
	ext v25.16b, v25.16b, v25.16b, #8
	eor v5.16b, v5.16b, v25.16b
	ldr q25, [x10, #48]
	eor v6.16b, v6.16b, v25.16b
	ext v25.16b, v25.16b, v25.16b, #8
	eor v7.16b, v7.16b, v25.16b
	ldr x9, [x2, #64]
	dup v25.2d, x9
	eor v8.16b, v8.16b, v25.16b
	sub x9, x1, #72
	cbz x9, 21f
	add x10, x2, #72
	ldr q25, [x10, #0]
	eor v9.16b, v9.16b, v25.16b
	ext v25.16b, v25.16b, v25.16b, #8
	eor v10.16b, v10.16b, v25.16b
	ldr q25, [x10, #16]
	eor v11.16b, v11.16b, v25.16b
	ext v25.16b, v25.16b, v25.16b, #8
	eor v12.16b, v12.16b, v25.16b
	sub x9, x1, #104
	cbz x9, 22f
	add x10, x2, #104
	ldr q25, [x10, #0]
	eor v13.16b, v13.16b, v25.16b
	ext v25.16b, v25.16b, v25.16b, #8
	eor v14.16b, v14.16b, v25.16b
	ldr q25, [x10, #16]
	eor v15.16b, v15.16b, v25.16b
	ext v25.16b, v25.16b, v25.16b, #8
	eor v16.16b, v16.16b, v25.16b
	sub x9, x1, #136
	cbz x9, 23f
	ldr x9, [x2, #136]
	dup v25.2d, x9
	eor v17.16b, v17.16b, v25.16b
	sub x9, x1, #144
	cbz x9, 24f
	add x10, x2, #144
	ldr q25, [x10, #0]
	eor v18.16b, v18.16b, v25.16b
	ext v25.16b, v25.16b, v25.16b, #8
	eor v19.16b, v19.16b, v25.16b
	ldr x9, [x2, #160]
	dup v25.2d, x9
	eor v20.16b, v20.16b, v25.16b
24:
23:
22:
21:
	add x16, x4, #0
	movz x17, #12, lsl #0
25:
	eor3 v25.16b, v0.16b, v5.16b, v10.16b
	eor3 v25.16b, v25.16b, v15.16b, v20.16b
	eor3 v26.16b, v1.16b, v6.16b, v11.16b
	eor3 v26.16b, v26.16b, v16.16b, v21.16b
	eor3 v27.16b, v2.16b, v7.16b, v12.16b
	eor3 v27.16b, v27.16b, v17.16b, v22.16b
	eor3 v28.16b, v3.16b, v8.16b, v13.16b
	eor3 v28.16b, v28.16b, v18.16b, v23.16b
	eor3 v29.16b, v4.16b, v9.16b, v14.16b
	eor3 v29.16b, v29.16b, v19.16b, v24.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	eor v0.16b, v0.16b, v30.16b
	xar v5.2d, v5.2d, v30.2d, #28
	xar v10.2d, v10.2d, v30.2d, #61
	xar v15.2d, v15.2d, v30.2d, #23
	xar v20.2d, v20.2d, v30.2d, #46
	xar v2.2d, v2.2d, v26.2d, #2
	xar v7.2d, v7.2d, v26.2d, #58
	xar v12.2d, v12.2d, v26.2d, #21
	xar v17.2d, v17.2d, v26.2d, #49
	xar v22.2d, v22.2d, v26.2d, #3
	xar v4.2d, v4.2d, v28.2d, #37
	xar v9.2d, v9.2d, v28.2d, #44
	xar v14.2d, v14.2d, v28.2d, #25
	xar v19.2d, v19.2d, v28.2d, #56
	xar v24.2d, v24.2d, v28.2d, #50
	xar v29.2d, v6.2d, v25.2d, #20
	xar v31.2d, v18.2d, v27.2d, #43
	bcax v6.16b, v31.16b, v0.16b, v24.16b
	bcax v18.16b, v24.16b, v29.16b, v0.16b
	bcax v24.16b, v12.16b, v24.16b, v31.16b
	bcax v0.16b, v0.16b, v12.16b, v29.16b
	bcax v12.16b, v29.16b, v31.16b, v12.16b
	xar v29.2d, v16.2d, v25.2d, #19
	xar v31.2d, v3.2d, v27.2d, #36
	bcax v16.16b, v31.16b, v10.16b, v9.16b
	bcax v3.16b, v9.16b, v29.16b, v10.16b
	bcax v9.16b, v22.16b, v9.16b, v31.16b
	bcax v10.16b, v10.16b, v22.16b, v29.16b
	bcax v22.16b, v29.16b, v31.16b, v22.16b
	xar v29.2d, v1.2d, v25.2d, #63
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v1.16b, v31.16b, v20.16b, v19.16b
	bcax v13.16b, v19.16b, v29.16b, v20.16b
	bcax v19.16b, v7.16b, v19.16b, v31.16b
	bcax v20.16b, v20.16b, v7.16b, v29.16b
	bcax v7.16b, v29.16b, v31.16b, v7.16b
	xar v29.2d, v11.2d, v25.2d, #54
	xar v31.2d, v23.2d, v27.2d, #8
	bcax v11.16b, v31.16b, v5.16b, v4.16b
	bcax v23.16b, v4.16b, v29.16b, v5.16b
	bcax v4.16b, v17.16b, v4.16b, v31.16b
	bcax v5.16b, v5.16b, v17.16b, v29.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v8.2d, v27.2d, #9
	bcax v21.16b, v31.16b, v15.16b, v14.16b
	bcax v8.16b, v14.16b, v29.16b, v15.16b
	bcax v14.16b, v2.16b, v14.16b, v31.16b
	bcax v15.16b, v15.16b, v2.16b, v29.16b
	bcax v2.16b, v29.16b, v31.16b, v2.16b
	ldr q31, [x16, #0]
	eor v0.16b, v0.16b, v31.16b
	eor3 v25.16b, v0.16b, v16.16b, v7.16b
	eor3 v25.16b, v25.16b, v23.16b, v14.16b
	eor3 v26.16b, v12.16b, v3.16b, v19.16b
	eor3 v26.16b, v26.16b, v5.16b, v21.16b
	eor3 v27.16b, v24.16b, v10.16b, v1.16b
	eor3 v27.16b, v27.16b, v17.16b, v8.16b
	eor3 v28.16b, v6.16b, v22.16b, v13.16b
	eor3 v28.16b, v28.16b, v4.16b, v15.16b
	eor3 v29.16b, v18.16b, v9.16b, v20.16b
	eor3 v29.16b, v29.16b, v11.16b, v2.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	eor v0.16b, v0.16b, v30.16b
	xar v16.2d, v16.2d, v30.2d, #28
	xar v7.2d, v7.2d, v30.2d, #61
	xar v23.2d, v23.2d, v30.2d, #23
	xar v14.2d, v14.2d, v30.2d, #46
	xar v24.2d, v24.2d, v26.2d, #2
	xar v10.2d, v10.2d, v26.2d, #58
	xar v1.2d, v1.2d, v26.2d, #21
	xar v17.2d, v17.2d, v26.2d, #49
	xar v8.2d, v8.2d, v26.2d, #3
	xar v18.2d, v18.2d, v28.2d, #37
	xar v9.2d, v9.2d, v28.2d, #44
	xar v20.2d, v20.2d, v28.2d, #25
	xar v11.2d, v11.2d, v28.2d, #56
	xar v2.2d, v2.2d, v28.2d, #50
	xar v29.2d, v3.2d, v25.2d, #20
	xar v31.2d, v4.2d, v27.2d, #43
	bcax v3.16b, v31.16b, v0.16b, v2.16b
	bcax v4.16b, v2.16b, v29.16b, v0.16b
	bcax v2.16b, v1.16b, v2.16b, v31.16b
	bcax v0.16b, v0.16b, v1.16b, v29.16b
	bcax v1.16b, v29.16b, v31.16b, v1.16b
	xar v29.2d, v5.2d, v25.2d, #19
	xar v31.2d, v6.2d, v27.2d, #36
	bcax v5.16b, v31.16b, v7.16b, v9.16b
	bcax v6.16b, v9.16b, v29.16b, v7.16b
	bcax v9.16b, v8.16b, v9.16b, v31.16b
	bcax v7.16b, v7.16b, v8.16b, v29.16b
	bcax v8.16b, v29.16b, v31.16b, v8.16b
	xar v29.2d, v12.2d, v25.2d, #63
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v12.16b, v31.16b, v14.16b, v11.16b
	bcax v13.16b, v11.16b, v29.16b, v14.16b
	bcax v11.16b, v10.16b, v11.16b, v31.16b
	bcax v14.16b, v14.16b, v10.16b, v29.16b
	bcax v10.16b, v29.16b, v31.16b, v10.16b
	xar v29.2d, v19.2d, v25.2d, #54
	xar v31.2d, v15.2d, v27.2d, #8
	bcax v19.16b, v31.16b, v16.16b, v18.16b
	bcax v15.16b, v18.16b, v29.16b, v16.16b
	bcax v18.16b, v17.16b, v18.16b, v31.16b
	bcax v16.16b, v16.16b, v17.16b, v29.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v22.2d, v27.2d, #9
	bcax v21.16b, v31.16b, v23.16b, v20.16b
	bcax v22.16b, v20.16b, v29.16b, v23.16b
	bcax v20.16b, v24.16b, v20.16b, v31.16b
	bcax v23.16b, v23.16b, v24.16b, v29.16b
	bcax v24.16b, v29.16b, v31.16b, v24.16b
	ldr q31, [x16, #16]
	eor v0.16b, v0.16b, v31.16b
	add x16, x16, #32
	sub x17, x17, #1
	cbnz x17, 25b
	add x2, x2, x1
	sub x3, x3, x1
	sub x9, x3, x1
	lsr x9, x9, #63
	cbz x9, 20b
	zip1 v25.2d, v0.2d, v1.2d
	str q25, [x0, #0]
	zip1 v25.2d, v2.2d, v3.2d
	str q25, [x0, #16]
	zip1 v25.2d, v4.2d, v5.2d
	str q25, [x0, #32]
	zip1 v25.2d, v6.2d, v7.2d
	str q25, [x0, #48]
	zip1 v25.2d, v8.2d, v9.2d
	str q25, [x0, #64]
	zip1 v25.2d, v10.2d, v11.2d
	str q25, [x0, #80]
	zip1 v25.2d, v12.2d, v13.2d
	str q25, [x0, #96]
	zip1 v25.2d, v14.2d, v15.2d
	str q25, [x0, #112]
	zip1 v25.2d, v16.2d, v17.2d
	str q25, [x0, #128]
	zip1 v25.2d, v18.2d, v19.2d
	str q25, [x0, #144]
	zip1 v25.2d, v20.2d, v21.2d
	str q25, [x0, #160]
	zip1 v25.2d, v22.2d, v23.2d
	str q25, [x0, #176]
	umov x16, v24.d[0]
	str x16, [x0, #192]
	ldr q8, [x4, #384]
	ldr q9, [x4, #400]
	ldr q10, [x4, #416]
	ldr q11, [x4, #432]
	ldr q12, [x4, #448]
	ldr q13, [x4, #464]
	ldr q14, [x4, #480]
	ldr q15, [x4, #496]
	add x0, x3, #0
	ret
	.p2align 6







.globl vg_keccak_absorb_blocks
.globl _vg_keccak_absorb_blocks
.p2align 6
vg_keccak_absorb_blocks:
_vg_keccak_absorb_blocks:
	dup v16.2d, x19
	dup v17.2d, x20
	dup v18.2d, x21
	dup v19.2d, x22
	dup v20.2d, x23
	dup v21.2d, x24
	dup v22.2d, x25
	dup v23.2d, x26
	dup v24.2d, x27
	dup v25.2d, x28
	dup v26.2d, x30
	dup v29.2d, x0
	dup v30.2d, x4
	dup v0.2d, x1
	dup v1.2d, x2
	dup v2.2d, x3
	umov x16, v29.d[0]
	ldr x0, [x16, #0]
	ldr x1, [x16, #8]
	ror x1, x1, #18
	ldr x2, [x16, #16]
	ror x2, x2, #33
	ldr x3, [x16, #24]
	ldr x4, [x16, #32]
	ror x4, x4, #33
	ldr x5, [x16, #40]
	ror x5, x5, #28
	ldr x6, [x16, #48]
	ror x6, x6, #38
	ldr x7, [x16, #56]
	ror x7, x7, #18
	ldr x8, [x16, #64]
	ror x8, x8, #28
	ldr x9, [x16, #72]
	ror x9, x9, #18
	ldr x10, [x16, #80]
	ror x10, x10, #56
	ldr x11, [x16, #88]
	ror x11, x11, #31
	ldr x12, [x16, #96]
	ror x12, x12, #49
	ldr x13, [x16, #104]
	ror x13, x13, #31
	ldr x14, [x16, #112]
	ror x14, x14, #49
	ldr x15, [x16, #120]
	ror x15, x15, #60
	ldr x19, [x16, #128]
	ldr x20, [x16, #136]
	ror x20, x20, #41
	ldr x21, [x16, #144]
	ror x21, x21, #56
	ldr x22, [x16, #152]
	ror x22, x22, #23
	ldr x23, [x16, #160]
	ror x23, x23, #31
	ldr x24, [x16, #168]
	ror x24, x24, #19
	ldr x25, [x16, #176]
	ror x25, x25, #21
	ldr x26, [x16, #184]
	ror x26, x26, #31
	ldr x27, [x16, #192]
	ror x27, x27, #19
20:
	umov x16, v1.d[0]
	ldr x17, [x16, #0]
	eor x0, x0, x17
	ldr x17, [x16, #8]
	eor x1, x1, x17, ror #18
	ldr x17, [x16, #16]
	eor x2, x2, x17, ror #33
	ldr x17, [x16, #24]
	eor x3, x3, x17
	ldr x17, [x16, #32]
	eor x4, x4, x17, ror #33
	ldr x17, [x16, #40]
	eor x5, x5, x17, ror #28
	ldr x17, [x16, #48]
	eor x6, x6, x17, ror #38
	ldr x17, [x16, #56]
	eor x7, x7, x17, ror #18
	ldr x17, [x16, #64]
	eor x8, x8, x17, ror #28
	umov x17, v0.d[0]
	sub x17, x17, #72
	cbz x17, 21f
	ldr x17, [x16, #72]
	eor x9, x9, x17, ror #18
	ldr x17, [x16, #80]
	eor x10, x10, x17, ror #56
	ldr x17, [x16, #88]
	eor x11, x11, x17, ror #31
	ldr x17, [x16, #96]
	eor x12, x12, x17, ror #49
	umov x17, v0.d[0]
	sub x17, x17, #104
	cbz x17, 22f
	ldr x17, [x16, #104]
	eor x13, x13, x17, ror #31
	ldr x17, [x16, #112]
	eor x14, x14, x17, ror #49
	ldr x17, [x16, #120]
	eor x15, x15, x17, ror #60
	ldr x17, [x16, #128]
	eor x19, x19, x17
	umov x17, v0.d[0]
	sub x17, x17, #136
	cbz x17, 23f
	ldr x17, [x16, #136]
	eor x20, x20, x17, ror #41
	umov x17, v0.d[0]
	sub x17, x17, #144
	cbz x17, 24f
	ldr x17, [x16, #144]
	eor x21, x21, x17, ror #56
	ldr x17, [x16, #152]
	eor x22, x22, x17, ror #23
	ldr x17, [x16, #160]
	eor x23, x23, x17, ror #31
24:
23:
22:
21:
	umov x16, v1.d[0]
	umov x17, v0.d[0]
	add x16, x16, x17
	dup v1.2d, x16
	umov x28, v30.d[0]
	bl vg_keccak_f1600_lanes
	umov x16, v2.d[0]
	umov x17, v0.d[0]
	sub x16, x16, x17
	dup v2.2d, x16
	sub x17, x16, x17
	lsr x17, x17, #63
	cbz x17, 20b
	umov x16, v29.d[0]
	str x0, [x16, #0]
	ror x1, x1, #46
	str x1, [x16, #8]
	ror x2, x2, #31
	str x2, [x16, #16]
	str x3, [x16, #24]
	ror x4, x4, #31
	str x4, [x16, #32]
	ror x5, x5, #36
	str x5, [x16, #40]
	ror x6, x6, #26
	str x6, [x16, #48]
	ror x7, x7, #46
	str x7, [x16, #56]
	ror x8, x8, #36
	str x8, [x16, #64]
	ror x9, x9, #46
	str x9, [x16, #72]
	ror x10, x10, #8
	str x10, [x16, #80]
	ror x11, x11, #33
	str x11, [x16, #88]
	ror x12, x12, #15
	str x12, [x16, #96]
	ror x13, x13, #33
	str x13, [x16, #104]
	ror x14, x14, #15
	str x14, [x16, #112]
	ror x15, x15, #4
	str x15, [x16, #120]
	str x19, [x16, #128]
	ror x20, x20, #23
	str x20, [x16, #136]
	ror x21, x21, #8
	str x21, [x16, #144]
	ror x22, x22, #41
	str x22, [x16, #152]
	ror x23, x23, #33
	str x23, [x16, #160]
	ror x24, x24, #45
	str x24, [x16, #168]
	ror x25, x25, #43
	str x25, [x16, #176]
	ror x26, x26, #33
	str x26, [x16, #184]
	ror x27, x27, #45
	str x27, [x16, #192]
	umov x19, v16.d[0]
	umov x20, v17.d[0]
	umov x21, v18.d[0]
	umov x22, v19.d[0]
	umov x23, v20.d[0]
	umov x24, v21.d[0]
	umov x25, v22.d[0]
	umov x26, v23.d[0]
	umov x27, v24.d[0]
	umov x28, v25.d[0]
	umov x30, v26.d[0]
	umov x0, v2.d[0]
	ret
	.p2align 6

.p2align 8
LVG_KECCAK_RC:
.byte 1,0,0,0,0,0,0,0,130,128,0,0,0,0,0,0
.byte 138,128,0,0,0,0,0,128,0,128,0,128,0,0,0,128
.byte 139,128,0,0,0,0,0,0,1,0,0,128,0,0,0,0
.byte 129,128,0,128,0,0,0,128,9,128,0,0,0,0,0,128
.byte 138,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0
.byte 9,128,0,128,0,0,0,0,10,0,0,128,0,0,0,0
.byte 139,128,0,128,0,0,0,0,139,0,0,0,0,0,0,128
.byte 137,128,0,0,0,0,0,128,3,128,0,0,0,0,0,128
.byte 2,128,0,0,0,0,0,128,128,0,0,0,0,0,0,128
.byte 10,128,0,0,0,0,0,0,10,0,0,128,0,0,0,128
.byte 129,128,0,128,0,0,0,128,128,128,0,0,0,0,0,128
.byte 1,0,0,128,0,0,0,0,8,128,0,128,0,0,0,128
.p2align 8
LVG_KECCAK_RC_PAIRS:
.byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.byte 130,128,0,0,0,0,0,0,130,128,0,0,0,0,0,0
.byte 138,128,0,0,0,0,0,128,138,128,0,0,0,0,0,128
.byte 0,128,0,128,0,0,0,128,0,128,0,128,0,0,0,128
.byte 139,128,0,0,0,0,0,0,139,128,0,0,0,0,0,0
.byte 1,0,0,128,0,0,0,0,1,0,0,128,0,0,0,0
.byte 129,128,0,128,0,0,0,128,129,128,0,128,0,0,0,128
.byte 9,128,0,0,0,0,0,128,9,128,0,0,0,0,0,128
.byte 138,0,0,0,0,0,0,0,138,0,0,0,0,0,0,0
.byte 136,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0
.byte 9,128,0,128,0,0,0,0,9,128,0,128,0,0,0,0
.byte 10,0,0,128,0,0,0,0,10,0,0,128,0,0,0,0
.byte 139,128,0,128,0,0,0,0,139,128,0,128,0,0,0,0
.byte 139,0,0,0,0,0,0,128,139,0,0,0,0,0,0,128
.byte 137,128,0,0,0,0,0,128,137,128,0,0,0,0,0,128
.byte 3,128,0,0,0,0,0,128,3,128,0,0,0,0,0,128
.byte 2,128,0,0,0,0,0,128,2,128,0,0,0,0,0,128
.byte 128,0,0,0,0,0,0,128,128,0,0,0,0,0,0,128
.byte 10,128,0,0,0,0,0,0,10,128,0,0,0,0,0,0
.byte 10,0,0,128,0,0,0,128,10,0,0,128,0,0,0,128
.byte 129,128,0,128,0,0,0,128,129,128,0,128,0,0,0,128
.byte 128,128,0,0,0,0,0,128,128,128,0,0,0,0,0,128
.byte 1,0,0,128,0,0,0,0,1,0,0,128,0,0,0,0
.byte 8,128,0,128,0,0,0,128,8,128,0,128,0,0,0,128

.text
.globl poly4b
.globl _poly4b
.p2align 6
poly4b:
_poly4b:
	str x19, [x2, #7968]
	str x20, [x2, #7976]
	str x21, [x2, #7984]
	str x22, [x2, #7992]
	str x23, [x2, #8000]
	str x24, [x2, #8008]
	str x25, [x2, #8016]
	str x26, [x2, #8024]
	str x27, [x2, #8032]
	str x28, [x2, #8040]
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
	add x2, x19, #400
	add x3, x20, #68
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
	str x4, [x19, #7920]
	str x4, [x19, #7928]
	add x22, x19, #0
	add x23, x19, #400
	add x24, x19, #840
	add x25, x19, #1848
	add x26, x19, #2856
	add x27, x19, #3864
	movz x28, #5, lsl #0
	ldr q0, [x22, #0]
	ldr q1, [x22, #16]
	ldr q2, [x22, #32]
	ldr q3, [x22, #48]
	ldr q4, [x22, #64]
	ldr q5, [x22, #80]
	ldr q6, [x22, #96]
	ldr q7, [x22, #112]
	ldr q8, [x22, #128]
	ldr q9, [x22, #144]
	ldr q10, [x22, #160]
	ldr q11, [x22, #176]
	ldr q12, [x22, #192]
	ldr q13, [x22, #208]
	ldr q14, [x22, #224]
	ldr q15, [x22, #240]
	ldr q16, [x22, #256]
	ldr q17, [x22, #272]
	ldr q18, [x22, #288]
	ldr q19, [x22, #304]
	ldr q20, [x22, #320]
	ldr q21, [x22, #336]
	ldr q22, [x22, #352]
	ldr q23, [x22, #368]
	ldr q24, [x22, #384]
	movz x28, #5, lsl #0
	add x15, x19, #3648
	add x15, x15, #3648
	adr x16, LVG_KECCAK_RC_PAIRS
	ldr q31, [x16, #0]
	str q31, [x15, #0]
	ldr q31, [x16, #16]
	str q31, [x15, #16]
	ldr q31, [x16, #32]
	str q31, [x15, #32]
	ldr q31, [x16, #48]
	str q31, [x15, #48]
	ldr q31, [x16, #64]
	str q31, [x15, #64]
	ldr q31, [x16, #80]
	str q31, [x15, #80]
	ldr q31, [x16, #96]
	str q31, [x15, #96]
	ldr q31, [x16, #112]
	str q31, [x15, #112]
	ldr q31, [x16, #128]
	str q31, [x15, #128]
	ldr q31, [x16, #144]
	str q31, [x15, #144]
	ldr q31, [x16, #160]
	str q31, [x15, #160]
	ldr q31, [x16, #176]
	str q31, [x15, #176]
	ldr q31, [x16, #192]
	str q31, [x15, #192]
	ldr q31, [x16, #208]
	str q31, [x15, #208]
	ldr q31, [x16, #224]
	str q31, [x15, #224]
	ldr q31, [x16, #240]
	str q31, [x15, #240]
	ldr q31, [x16, #256]
	str q31, [x15, #256]
	ldr q31, [x16, #272]
	str q31, [x15, #272]
	ldr q31, [x16, #288]
	str q31, [x15, #288]
	ldr q31, [x16, #304]
	str q31, [x15, #304]
	ldr q31, [x16, #320]
	str q31, [x15, #320]
	ldr q31, [x16, #336]
	str q31, [x15, #336]
	ldr q31, [x16, #352]
	str q31, [x15, #352]
	ldr q31, [x16, #368]
	str q31, [x15, #368]
20:
	add x16, x15, #0
	movz x17, #12, lsl #0
21:
	eor v26.16b, v1.16b, v6.16b
	eor3 v28.16b, v3.16b, v8.16b, v13.16b
	eor v25.16b, v0.16b, v5.16b
	eor3 v29.16b, v4.16b, v9.16b, v14.16b
	eor v26.16b, v26.16b, v11.16b
	eor3 v27.16b, v2.16b, v7.16b, v12.16b
	eor v25.16b, v25.16b, v10.16b
	eor3 v29.16b, v29.16b, v19.16b, v24.16b
	eor v26.16b, v26.16b, v16.16b
	eor3 v28.16b, v28.16b, v18.16b, v23.16b
	eor v25.16b, v25.16b, v15.16b
	eor3 v27.16b, v27.16b, v17.16b, v22.16b
	eor v26.16b, v26.16b, v21.16b
	eor v25.16b, v25.16b, v20.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	eor v0.16b, v0.16b, v30.16b
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	xar v29.2d, v6.2d, v25.2d, #20
	xar v24.2d, v24.2d, v28.2d, #50
	xar v31.2d, v18.2d, v27.2d, #43
	bic v18.16b, v29.16b, v0.16b
	xar v20.2d, v20.2d, v30.2d, #46
	bic v6.16b, v0.16b, v24.16b
	xar v15.2d, v15.2d, v30.2d, #23
	eor v18.16b, v18.16b, v24.16b
	xar v10.2d, v10.2d, v30.2d, #61
	eor v6.16b, v6.16b, v31.16b
	xar v5.2d, v5.2d, v30.2d, #28
	bic v30.16b, v24.16b, v31.16b
	xar v12.2d, v12.2d, v26.2d, #21
	xar v9.2d, v9.2d, v28.2d, #44
	eor v24.16b, v30.16b, v12.16b
	xar v22.2d, v22.2d, v26.2d, #3
	bic v30.16b, v12.16b, v29.16b
	xar v19.2d, v19.2d, v28.2d, #56
	xar v7.2d, v7.2d, v26.2d, #58
	eor v0.16b, v30.16b, v0.16b
	xar v17.2d, v17.2d, v26.2d, #49
	bic v30.16b, v31.16b, v12.16b
	xar v31.2d, v3.2d, v27.2d, #36
	xar v4.2d, v4.2d, v28.2d, #37
	eor v12.16b, v30.16b, v29.16b
	xar v29.2d, v16.2d, v25.2d, #19
	bic v30.16b, v9.16b, v31.16b
	xar v2.2d, v2.2d, v26.2d, #2
	bic v3.16b, v29.16b, v10.16b
	xar v14.2d, v14.2d, v28.2d, #25
	bic v16.16b, v10.16b, v9.16b
	bcax v10.16b, v10.16b, v22.16b, v29.16b
	eor v3.16b, v3.16b, v9.16b
	eor v9.16b, v30.16b, v22.16b
	eor v16.16b, v16.16b, v31.16b
	bcax v22.16b, v29.16b, v31.16b, v22.16b
	xar v29.2d, v1.2d, v25.2d, #63
	eor v26.16b, v12.16b, v3.16b
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v13.16b, v19.16b, v29.16b, v20.16b
	bcax v1.16b, v31.16b, v20.16b, v19.16b
	bcax v20.16b, v20.16b, v7.16b, v29.16b
	bcax v19.16b, v7.16b, v19.16b, v31.16b
	bcax v7.16b, v29.16b, v31.16b, v7.16b
	xar v31.2d, v23.2d, v27.2d, #8
	eor v26.16b, v26.16b, v19.16b
	xar v29.2d, v11.2d, v25.2d, #54
	bcax v11.16b, v31.16b, v5.16b, v4.16b
	bcax v23.16b, v4.16b, v29.16b, v5.16b
	bcax v5.16b, v5.16b, v17.16b, v29.16b
	bcax v4.16b, v17.16b, v4.16b, v31.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	eor v26.16b, v26.16b, v5.16b
	xar v31.2d, v8.2d, v27.2d, #9
	xar v29.2d, v21.2d, v25.2d, #62
	bcax v21.16b, v31.16b, v15.16b, v14.16b
	bcax v8.16b, v14.16b, v29.16b, v15.16b
	bcax v15.16b, v15.16b, v2.16b, v29.16b
	eor v26.16b, v26.16b, v21.16b
	bcax v14.16b, v2.16b, v14.16b, v31.16b
	bcax v2.16b, v29.16b, v31.16b, v2.16b
	ldr q31, [x16, #0]
	eor3 v29.16b, v18.16b, v9.16b, v20.16b
	eor3 v28.16b, v6.16b, v22.16b, v13.16b
	eor3 v27.16b, v24.16b, v10.16b, v1.16b
	eor v0.16b, v0.16b, v31.16b
	eor3 v29.16b, v29.16b, v11.16b, v2.16b
	eor3 v28.16b, v28.16b, v4.16b, v15.16b
	eor v25.16b, v0.16b, v16.16b
	rax1 v30.2d, v29.2d, v26.2d
	eor3 v27.16b, v27.16b, v17.16b, v8.16b
	eor v25.16b, v25.16b, v7.16b
	rax1 v26.2d, v26.2d, v28.2d
	eor v0.16b, v0.16b, v30.16b
	xar v16.2d, v16.2d, v30.2d, #28
	eor v25.16b, v25.16b, v23.16b
	xar v7.2d, v7.2d, v30.2d, #61
	xar v23.2d, v23.2d, v30.2d, #23
	eor v25.16b, v25.16b, v14.16b
	xar v14.2d, v14.2d, v30.2d, #46
	xar v1.2d, v1.2d, v26.2d, #21
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	xar v29.2d, v3.2d, v25.2d, #20
	xar v2.2d, v2.2d, v28.2d, #50
	xar v31.2d, v4.2d, v27.2d, #43
	bic v4.16b, v29.16b, v0.16b
	bic v3.16b, v0.16b, v2.16b
	xar v9.2d, v9.2d, v28.2d, #44
	bic v30.16b, v2.16b, v31.16b
	xar v8.2d, v8.2d, v26.2d, #3
	eor v4.16b, v4.16b, v2.16b
	xar v11.2d, v11.2d, v28.2d, #56
	eor v2.16b, v30.16b, v1.16b
	xar v10.2d, v10.2d, v26.2d, #58
	bic v30.16b, v1.16b, v29.16b
	xar v18.2d, v18.2d, v28.2d, #37
	eor v3.16b, v3.16b, v31.16b
	xar v17.2d, v17.2d, v26.2d, #49
	eor v0.16b, v30.16b, v0.16b
	xar v24.2d, v24.2d, v26.2d, #2
	bic v30.16b, v31.16b, v1.16b
	xar v31.2d, v6.2d, v27.2d, #36
	xar v20.2d, v20.2d, v28.2d, #25
	eor v1.16b, v30.16b, v29.16b
	xar v29.2d, v5.2d, v25.2d, #19
	bic v30.16b, v9.16b, v31.16b
	bic v5.16b, v7.16b, v9.16b
	bic v6.16b, v29.16b, v7.16b
	bcax v7.16b, v7.16b, v8.16b, v29.16b
	eor v5.16b, v5.16b, v31.16b
	eor v6.16b, v6.16b, v9.16b
	eor v9.16b, v30.16b, v8.16b
	bcax v8.16b, v29.16b, v31.16b, v8.16b
	xar v31.2d, v13.2d, v27.2d, #39
	xar v29.2d, v12.2d, v25.2d, #63
	bcax v12.16b, v31.16b, v14.16b, v11.16b
	bcax v13.16b, v11.16b, v29.16b, v14.16b
	bcax v14.16b, v14.16b, v10.16b, v29.16b
	bcax v11.16b, v10.16b, v11.16b, v31.16b
	bcax v10.16b, v29.16b, v31.16b, v10.16b
	xar v29.2d, v19.2d, v25.2d, #54
	xar v31.2d, v15.2d, v27.2d, #8
	bcax v15.16b, v18.16b, v29.16b, v16.16b
	bcax v19.16b, v31.16b, v16.16b, v18.16b
	bcax v16.16b, v16.16b, v17.16b, v29.16b
	bcax v18.16b, v17.16b, v18.16b, v31.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v22.2d, v27.2d, #9
	bcax v22.16b, v20.16b, v29.16b, v23.16b
	bcax v21.16b, v31.16b, v23.16b, v20.16b
	bcax v23.16b, v23.16b, v24.16b, v29.16b
	bcax v20.16b, v24.16b, v20.16b, v31.16b
	bcax v24.16b, v29.16b, v31.16b, v24.16b
	ldr q31, [x16, #16]
	eor v0.16b, v0.16b, v31.16b
	add x16, x16, #32
	sub x17, x17, #1
	cbnz x17, 21b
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
	add x25, x25, #168
	sub x28, x28, #1
	cbnz x28, 20b
	str q0, [x22, #0]
	str q1, [x22, #16]
	str q2, [x22, #32]
	str q3, [x22, #48]
	str q4, [x22, #64]
	str q5, [x22, #80]
	str q6, [x22, #96]
	str q7, [x22, #112]
	str q8, [x22, #128]
	str q9, [x22, #144]
	str q10, [x22, #160]
	str q11, [x22, #176]
	str q12, [x22, #192]
	str q13, [x22, #208]
	str q14, [x22, #224]
	str q15, [x22, #240]
	str q16, [x22, #256]
	str q17, [x22, #272]
	str q18, [x22, #288]
	str q19, [x22, #304]
	str q20, [x22, #320]
	str q21, [x22, #336]
	str q22, [x22, #352]
	str q23, [x22, #368]
	str q24, [x22, #384]
	ldr q0, [x23, #0]
	ldr q1, [x23, #16]
	ldr q2, [x23, #32]
	ldr q3, [x23, #48]
	ldr q4, [x23, #64]
	ldr q5, [x23, #80]
	ldr q6, [x23, #96]
	ldr q7, [x23, #112]
	ldr q8, [x23, #128]
	ldr q9, [x23, #144]
	ldr q10, [x23, #160]
	ldr q11, [x23, #176]
	ldr q12, [x23, #192]
	ldr q13, [x23, #208]
	ldr q14, [x23, #224]
	ldr q15, [x23, #240]
	ldr q16, [x23, #256]
	ldr q17, [x23, #272]
	ldr q18, [x23, #288]
	ldr q19, [x23, #304]
	ldr q20, [x23, #320]
	ldr q21, [x23, #336]
	ldr q22, [x23, #352]
	ldr q23, [x23, #368]
	ldr q24, [x23, #384]
	movz x28, #5, lsl #0
	add x15, x19, #3648
	add x15, x15, #3648
	adr x16, LVG_KECCAK_RC_PAIRS
	ldr q31, [x16, #0]
	str q31, [x15, #0]
	ldr q31, [x16, #16]
	str q31, [x15, #16]
	ldr q31, [x16, #32]
	str q31, [x15, #32]
	ldr q31, [x16, #48]
	str q31, [x15, #48]
	ldr q31, [x16, #64]
	str q31, [x15, #64]
	ldr q31, [x16, #80]
	str q31, [x15, #80]
	ldr q31, [x16, #96]
	str q31, [x15, #96]
	ldr q31, [x16, #112]
	str q31, [x15, #112]
	ldr q31, [x16, #128]
	str q31, [x15, #128]
	ldr q31, [x16, #144]
	str q31, [x15, #144]
	ldr q31, [x16, #160]
	str q31, [x15, #160]
	ldr q31, [x16, #176]
	str q31, [x15, #176]
	ldr q31, [x16, #192]
	str q31, [x15, #192]
	ldr q31, [x16, #208]
	str q31, [x15, #208]
	ldr q31, [x16, #224]
	str q31, [x15, #224]
	ldr q31, [x16, #240]
	str q31, [x15, #240]
	ldr q31, [x16, #256]
	str q31, [x15, #256]
	ldr q31, [x16, #272]
	str q31, [x15, #272]
	ldr q31, [x16, #288]
	str q31, [x15, #288]
	ldr q31, [x16, #304]
	str q31, [x15, #304]
	ldr q31, [x16, #320]
	str q31, [x15, #320]
	ldr q31, [x16, #336]
	str q31, [x15, #336]
	ldr q31, [x16, #352]
	str q31, [x15, #352]
	ldr q31, [x16, #368]
	str q31, [x15, #368]
22:
	add x16, x15, #0
	movz x17, #12, lsl #0
23:
	eor v26.16b, v1.16b, v6.16b
	eor3 v28.16b, v3.16b, v8.16b, v13.16b
	eor v25.16b, v0.16b, v5.16b
	eor3 v29.16b, v4.16b, v9.16b, v14.16b
	eor v26.16b, v26.16b, v11.16b
	eor3 v27.16b, v2.16b, v7.16b, v12.16b
	eor v25.16b, v25.16b, v10.16b
	eor3 v29.16b, v29.16b, v19.16b, v24.16b
	eor v26.16b, v26.16b, v16.16b
	eor3 v28.16b, v28.16b, v18.16b, v23.16b
	eor v25.16b, v25.16b, v15.16b
	eor3 v27.16b, v27.16b, v17.16b, v22.16b
	eor v26.16b, v26.16b, v21.16b
	eor v25.16b, v25.16b, v20.16b
	rax1 v30.2d, v29.2d, v26.2d
	rax1 v26.2d, v26.2d, v28.2d
	rax1 v28.2d, v28.2d, v25.2d
	eor v0.16b, v0.16b, v30.16b
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	xar v29.2d, v6.2d, v25.2d, #20
	xar v24.2d, v24.2d, v28.2d, #50
	xar v31.2d, v18.2d, v27.2d, #43
	bic v18.16b, v29.16b, v0.16b
	xar v20.2d, v20.2d, v30.2d, #46
	bic v6.16b, v0.16b, v24.16b
	xar v15.2d, v15.2d, v30.2d, #23
	eor v18.16b, v18.16b, v24.16b
	xar v10.2d, v10.2d, v30.2d, #61
	eor v6.16b, v6.16b, v31.16b
	xar v5.2d, v5.2d, v30.2d, #28
	bic v30.16b, v24.16b, v31.16b
	xar v12.2d, v12.2d, v26.2d, #21
	xar v9.2d, v9.2d, v28.2d, #44
	eor v24.16b, v30.16b, v12.16b
	xar v22.2d, v22.2d, v26.2d, #3
	bic v30.16b, v12.16b, v29.16b
	xar v19.2d, v19.2d, v28.2d, #56
	xar v7.2d, v7.2d, v26.2d, #58
	eor v0.16b, v30.16b, v0.16b
	xar v17.2d, v17.2d, v26.2d, #49
	bic v30.16b, v31.16b, v12.16b
	xar v31.2d, v3.2d, v27.2d, #36
	xar v4.2d, v4.2d, v28.2d, #37
	eor v12.16b, v30.16b, v29.16b
	xar v29.2d, v16.2d, v25.2d, #19
	bic v30.16b, v9.16b, v31.16b
	xar v2.2d, v2.2d, v26.2d, #2
	bic v3.16b, v29.16b, v10.16b
	xar v14.2d, v14.2d, v28.2d, #25
	bic v16.16b, v10.16b, v9.16b
	bcax v10.16b, v10.16b, v22.16b, v29.16b
	eor v3.16b, v3.16b, v9.16b
	eor v9.16b, v30.16b, v22.16b
	eor v16.16b, v16.16b, v31.16b
	bcax v22.16b, v29.16b, v31.16b, v22.16b
	xar v29.2d, v1.2d, v25.2d, #63
	eor v26.16b, v12.16b, v3.16b
	xar v31.2d, v13.2d, v27.2d, #39
	bcax v13.16b, v19.16b, v29.16b, v20.16b
	bcax v1.16b, v31.16b, v20.16b, v19.16b
	bcax v20.16b, v20.16b, v7.16b, v29.16b
	bcax v19.16b, v7.16b, v19.16b, v31.16b
	bcax v7.16b, v29.16b, v31.16b, v7.16b
	xar v31.2d, v23.2d, v27.2d, #8
	eor v26.16b, v26.16b, v19.16b
	xar v29.2d, v11.2d, v25.2d, #54
	bcax v11.16b, v31.16b, v5.16b, v4.16b
	bcax v23.16b, v4.16b, v29.16b, v5.16b
	bcax v5.16b, v5.16b, v17.16b, v29.16b
	bcax v4.16b, v17.16b, v4.16b, v31.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	eor v26.16b, v26.16b, v5.16b
	xar v31.2d, v8.2d, v27.2d, #9
	xar v29.2d, v21.2d, v25.2d, #62
	bcax v21.16b, v31.16b, v15.16b, v14.16b
	bcax v8.16b, v14.16b, v29.16b, v15.16b
	bcax v15.16b, v15.16b, v2.16b, v29.16b
	eor v26.16b, v26.16b, v21.16b
	bcax v14.16b, v2.16b, v14.16b, v31.16b
	bcax v2.16b, v29.16b, v31.16b, v2.16b
	ldr q31, [x16, #0]
	eor3 v29.16b, v18.16b, v9.16b, v20.16b
	eor3 v28.16b, v6.16b, v22.16b, v13.16b
	eor3 v27.16b, v24.16b, v10.16b, v1.16b
	eor v0.16b, v0.16b, v31.16b
	eor3 v29.16b, v29.16b, v11.16b, v2.16b
	eor3 v28.16b, v28.16b, v4.16b, v15.16b
	eor v25.16b, v0.16b, v16.16b
	rax1 v30.2d, v29.2d, v26.2d
	eor3 v27.16b, v27.16b, v17.16b, v8.16b
	eor v25.16b, v25.16b, v7.16b
	rax1 v26.2d, v26.2d, v28.2d
	eor v0.16b, v0.16b, v30.16b
	xar v16.2d, v16.2d, v30.2d, #28
	eor v25.16b, v25.16b, v23.16b
	xar v7.2d, v7.2d, v30.2d, #61
	xar v23.2d, v23.2d, v30.2d, #23
	eor v25.16b, v25.16b, v14.16b
	xar v14.2d, v14.2d, v30.2d, #46
	xar v1.2d, v1.2d, v26.2d, #21
	rax1 v28.2d, v28.2d, v25.2d
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	xar v29.2d, v3.2d, v25.2d, #20
	xar v2.2d, v2.2d, v28.2d, #50
	xar v31.2d, v4.2d, v27.2d, #43
	bic v4.16b, v29.16b, v0.16b
	bic v3.16b, v0.16b, v2.16b
	xar v9.2d, v9.2d, v28.2d, #44
	bic v30.16b, v2.16b, v31.16b
	xar v8.2d, v8.2d, v26.2d, #3
	eor v4.16b, v4.16b, v2.16b
	xar v11.2d, v11.2d, v28.2d, #56
	eor v2.16b, v30.16b, v1.16b
	xar v10.2d, v10.2d, v26.2d, #58
	bic v30.16b, v1.16b, v29.16b
	xar v18.2d, v18.2d, v28.2d, #37
	eor v3.16b, v3.16b, v31.16b
	xar v17.2d, v17.2d, v26.2d, #49
	eor v0.16b, v30.16b, v0.16b
	xar v24.2d, v24.2d, v26.2d, #2
	bic v30.16b, v31.16b, v1.16b
	xar v31.2d, v6.2d, v27.2d, #36
	xar v20.2d, v20.2d, v28.2d, #25
	eor v1.16b, v30.16b, v29.16b
	xar v29.2d, v5.2d, v25.2d, #19
	bic v30.16b, v9.16b, v31.16b
	bic v5.16b, v7.16b, v9.16b
	bic v6.16b, v29.16b, v7.16b
	bcax v7.16b, v7.16b, v8.16b, v29.16b
	eor v5.16b, v5.16b, v31.16b
	eor v6.16b, v6.16b, v9.16b
	eor v9.16b, v30.16b, v8.16b
	bcax v8.16b, v29.16b, v31.16b, v8.16b
	xar v31.2d, v13.2d, v27.2d, #39
	xar v29.2d, v12.2d, v25.2d, #63
	bcax v12.16b, v31.16b, v14.16b, v11.16b
	bcax v13.16b, v11.16b, v29.16b, v14.16b
	bcax v14.16b, v14.16b, v10.16b, v29.16b
	bcax v11.16b, v10.16b, v11.16b, v31.16b
	bcax v10.16b, v29.16b, v31.16b, v10.16b
	xar v29.2d, v19.2d, v25.2d, #54
	xar v31.2d, v15.2d, v27.2d, #8
	bcax v15.16b, v18.16b, v29.16b, v16.16b
	bcax v19.16b, v31.16b, v16.16b, v18.16b
	bcax v16.16b, v16.16b, v17.16b, v29.16b
	bcax v18.16b, v17.16b, v18.16b, v31.16b
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	xar v29.2d, v21.2d, v25.2d, #62
	xar v31.2d, v22.2d, v27.2d, #9
	bcax v22.16b, v20.16b, v29.16b, v23.16b
	bcax v21.16b, v31.16b, v23.16b, v20.16b
	bcax v23.16b, v23.16b, v24.16b, v29.16b
	bcax v20.16b, v24.16b, v20.16b, v31.16b
	bcax v24.16b, v29.16b, v31.16b, v24.16b
	ldr q31, [x16, #16]
	eor v0.16b, v0.16b, v31.16b
	add x16, x16, #32
	sub x17, x17, #1
	cbnz x17, 23b
	trn1 v26.2d, v0.2d, v1.2d
	trn2 v27.2d, v0.2d, v1.2d
	str q26, [x26, #0]
	str q27, [x27, #0]
	trn1 v26.2d, v2.2d, v3.2d
	trn2 v27.2d, v2.2d, v3.2d
	str q26, [x26, #16]
	str q27, [x27, #16]
	trn1 v26.2d, v4.2d, v5.2d
	trn2 v27.2d, v4.2d, v5.2d
	str q26, [x26, #32]
	str q27, [x27, #32]
	trn1 v26.2d, v6.2d, v7.2d
	trn2 v27.2d, v6.2d, v7.2d
	str q26, [x26, #48]
	str q27, [x27, #48]
	trn1 v26.2d, v8.2d, v9.2d
	trn2 v27.2d, v8.2d, v9.2d
	str q26, [x26, #64]
	str q27, [x27, #64]
	trn1 v26.2d, v10.2d, v11.2d
	trn2 v27.2d, v10.2d, v11.2d
	str q26, [x26, #80]
	str q27, [x27, #80]
	trn1 v26.2d, v12.2d, v13.2d
	trn2 v27.2d, v12.2d, v13.2d
	str q26, [x26, #96]
	str q27, [x27, #96]
	trn1 v26.2d, v14.2d, v15.2d
	trn2 v27.2d, v14.2d, v15.2d
	str q26, [x26, #112]
	str q27, [x27, #112]
	trn1 v26.2d, v16.2d, v17.2d
	trn2 v27.2d, v16.2d, v17.2d
	str q26, [x26, #128]
	str q27, [x27, #128]
	trn1 v26.2d, v18.2d, v19.2d
	trn2 v27.2d, v18.2d, v19.2d
	str q26, [x26, #144]
	str q27, [x27, #144]
	umov x6, v20.d[0]
	umov x7, v20.d[1]
	str x6, [x26, #160]
	str x7, [x27, #160]
	add x26, x26, #168
	add x27, x27, #168
	sub x28, x28, #1
	cbnz x28, 22b
	str q0, [x23, #0]
	str q1, [x23, #16]
	str q2, [x23, #32]
	str q3, [x23, #48]
	str q4, [x23, #64]
	str q5, [x23, #80]
	str q6, [x23, #96]
	str q7, [x23, #112]
	str q8, [x23, #128]
	str q9, [x23, #144]
	str q10, [x23, #160]
	str q11, [x23, #176]
	str q12, [x23, #192]
	str q13, [x23, #208]
	str q14, [x23, #224]
	str q15, [x23, #240]
	str q16, [x23, #256]
	str q17, [x23, #272]
	str q18, [x23, #288]
	str q19, [x23, #304]
	str q20, [x23, #320]
	str q21, [x23, #336]
	str q22, [x23, #352]
	str q23, [x23, #368]
	str q24, [x23, #384]
	add x24, x19, #840
	add x25, x21, #0
	add x26, x19, #3952
	add x26, x26, #3952
	movz x27, #4, lsl #0
24:
	add x2, x24, #0
	add x3, x25, #0
	ldr x4, [x26, #0]
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	movz x5, #168, lsl #0
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	movz x10, #127, lsl #0
	add x1, x30, #0
	bl vg_mldsa_rej_ntt_parse
	add x30, x1, #0
	str x4, [x26, #0]
	add x24, x24, #1008
	add x25, x25, #1024
	add x26, x26, #8
	sub x27, x27, #1
	cbnz x27, 24b
	add x24, x19, #1344
	add x25, x21, #0
	add x26, x19, #3952
	add x26, x26, #3952
	movz x27, #4, lsl #0
25:
	add x2, x24, #0
	add x3, x25, #0
	ldr x4, [x26, #0]
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	movz x5, #112, lsl #0
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	movz x10, #127, lsl #0
	add x1, x30, #0
	bl vg_mldsa_rej_ntt_parse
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
	ldr x6, [x19, #7920]
	orr x27, x27, x6
	ldr x6, [x19, #7928]
	orr x27, x27, x6
	cbz x27, 26f
	add x22, x19, #0
	add x23, x19, #400
	add x24, x19, #840
	add x25, x19, #1848
	add x26, x19, #2856
	add x27, x19, #3864
	add x24, x24, #840
	add x25, x25, #840
	add x26, x26, #840
	add x27, x27, #840
	movz x28, #1, lsl #0
27:
	add x1, x19, #2440
	add x1, x1, #2440
	str x30, [x1, #128]
	add x0, x22, #0
	bl vg_keccak_f1600_x2_sha3
	ldr x30, [x19, #5008]
	ldr q0, [x22, #0]
	ldr q1, [x22, #16]
	ldr q2, [x22, #32]
	ldr q3, [x22, #48]
	ldr q4, [x22, #64]
	ldr q5, [x22, #80]
	ldr q6, [x22, #96]
	ldr q7, [x22, #112]
	ldr q8, [x22, #128]
	ldr q9, [x22, #144]
	ldr q10, [x22, #160]
	ldr q11, [x22, #176]
	ldr q12, [x22, #192]
	ldr q13, [x22, #208]
	ldr q14, [x22, #224]
	ldr q15, [x22, #240]
	ldr q16, [x22, #256]
	ldr q17, [x22, #272]
	ldr q18, [x22, #288]
	ldr q19, [x22, #304]
	ldr q20, [x22, #320]
	ldr q21, [x22, #336]
	ldr q22, [x22, #352]
	ldr q23, [x22, #368]
	ldr q24, [x22, #384]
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
	add x1, x19, #2440
	add x1, x1, #2440
	str x30, [x1, #128]
	add x0, x23, #0
	bl vg_keccak_f1600_x2_sha3
	ldr x30, [x19, #5008]
	ldr q0, [x23, #0]
	ldr q1, [x23, #16]
	ldr q2, [x23, #32]
	ldr q3, [x23, #48]
	ldr q4, [x23, #64]
	ldr q5, [x23, #80]
	ldr q6, [x23, #96]
	ldr q7, [x23, #112]
	ldr q8, [x23, #128]
	ldr q9, [x23, #144]
	ldr q10, [x23, #160]
	ldr q11, [x23, #176]
	ldr q12, [x23, #192]
	ldr q13, [x23, #208]
	ldr q14, [x23, #224]
	ldr q15, [x23, #240]
	ldr q16, [x23, #256]
	ldr q17, [x23, #272]
	ldr q18, [x23, #288]
	ldr q19, [x23, #304]
	ldr q20, [x23, #320]
	ldr q21, [x23, #336]
	ldr q22, [x23, #352]
	ldr q23, [x23, #368]
	ldr q24, [x23, #384]
	trn1 v26.2d, v0.2d, v1.2d
	trn2 v27.2d, v0.2d, v1.2d
	str q26, [x26, #0]
	str q27, [x27, #0]
	trn1 v26.2d, v2.2d, v3.2d
	trn2 v27.2d, v2.2d, v3.2d
	str q26, [x26, #16]
	str q27, [x27, #16]
	trn1 v26.2d, v4.2d, v5.2d
	trn2 v27.2d, v4.2d, v5.2d
	str q26, [x26, #32]
	str q27, [x27, #32]
	trn1 v26.2d, v6.2d, v7.2d
	trn2 v27.2d, v6.2d, v7.2d
	str q26, [x26, #48]
	str q27, [x27, #48]
	trn1 v26.2d, v8.2d, v9.2d
	trn2 v27.2d, v8.2d, v9.2d
	str q26, [x26, #64]
	str q27, [x27, #64]
	trn1 v26.2d, v10.2d, v11.2d
	trn2 v27.2d, v10.2d, v11.2d
	str q26, [x26, #80]
	str q27, [x27, #80]
	trn1 v26.2d, v12.2d, v13.2d
	trn2 v27.2d, v12.2d, v13.2d
	str q26, [x26, #96]
	str q27, [x27, #96]
	trn1 v26.2d, v14.2d, v15.2d
	trn2 v27.2d, v14.2d, v15.2d
	str q26, [x26, #112]
	str q27, [x27, #112]
	trn1 v26.2d, v16.2d, v17.2d
	trn2 v27.2d, v16.2d, v17.2d
	str q26, [x26, #128]
	str q27, [x27, #128]
	trn1 v26.2d, v18.2d, v19.2d
	trn2 v27.2d, v18.2d, v19.2d
	str q26, [x26, #144]
	str q27, [x27, #144]
	umov x6, v20.d[0]
	umov x7, v20.d[1]
	str x6, [x26, #160]
	str x7, [x27, #160]
	add x24, x24, #168
	add x25, x25, #168
	add x26, x26, #168
	add x27, x27, #168
	sub x28, x28, #1
	cbnz x28, 27b
	add x24, x19, #1680
	add x25, x21, #0
	add x26, x19, #3952
	add x26, x26, #3952
	movz x27, #4, lsl #0
28:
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
	bl vg_mldsa_rej_ntt_parse
	add x30, x1, #0
	str x4, [x26, #0]
	add x24, x24, #1008
	add x25, x25, #1024
	add x26, x26, #8
	sub x27, x27, #1
	cbnz x27, 28b
	ldr x27, [x19, #7904]
	ldr x6, [x19, #7912]
	orr x27, x27, x6
	ldr x6, [x19, #7920]
	orr x27, x27, x6
	ldr x6, [x19, #7928]
	orr x27, x27, x6
26:
	cbz x27, 29f
	ldr x4, [x19, #7904]
	cbz x4, 210f
	add x3, x21, #0
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	add x6, x19, #840
	add x6, x6, #1005
	ldr w6, [x6, #0]
	movz x7, #65535, lsl #0
	movk x7, #127, lsl #16
	and x6, x6, x7
	movz x7, #57345, lsl #0
	movk x7, #127, lsl #16
	sub x6, x6, x7
	lsr x6, x6, #63
	movz x7, #1, lsl #0
	sub x6, x7, x6
	sub x4, x4, x6
	lsl x6, x6, #2
	add x3, x3, x6
	movz x9, #0, lsl #0
	cbz x4, 211f
212:
	str w9, [x3, #0]
	add x3, x3, #4
	sub x4, x4, #1
	cbnz x4, 212b
211:
210:
	ldr x4, [x19, #7912]
	cbz x4, 213f
	add x3, x21, #1024
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	add x6, x19, #1848
	add x6, x6, #1005
	ldr w6, [x6, #0]
	movz x7, #65535, lsl #0
	movk x7, #127, lsl #16
	and x6, x6, x7
	movz x7, #57345, lsl #0
	movk x7, #127, lsl #16
	sub x6, x6, x7
	lsr x6, x6, #63
	movz x7, #1, lsl #0
	sub x6, x7, x6
	sub x4, x4, x6
	lsl x6, x6, #2
	add x3, x3, x6
	movz x9, #0, lsl #0
	cbz x4, 214f
215:
	str w9, [x3, #0]
	add x3, x3, #4
	sub x4, x4, #1
	cbnz x4, 215b
214:
213:
	ldr x4, [x19, #7920]
	cbz x4, 216f
	add x3, x21, #2048
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	add x6, x19, #2856
	add x6, x6, #1005
	ldr w6, [x6, #0]
	movz x7, #65535, lsl #0
	movk x7, #127, lsl #16
	and x6, x6, x7
	movz x7, #57345, lsl #0
	movk x7, #127, lsl #16
	sub x6, x6, x7
	lsr x6, x6, #63
	movz x7, #1, lsl #0
	sub x6, x7, x6
	sub x4, x4, x6
	lsl x6, x6, #2
	add x3, x3, x6
	movz x9, #0, lsl #0
	cbz x4, 217f
218:
	str w9, [x3, #0]
	add x3, x3, #4
	sub x4, x4, #1
	cbnz x4, 218b
217:
216:
	ldr x4, [x19, #7928]
	cbz x4, 219f
	add x3, x21, #3072
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	add x6, x19, #3864
	add x6, x6, #1005
	ldr w6, [x6, #0]
	movz x7, #65535, lsl #0
	movk x7, #127, lsl #16
	and x6, x6, x7
	movz x7, #57345, lsl #0
	movk x7, #127, lsl #16
	sub x6, x6, x7
	lsr x6, x6, #63
	movz x7, #1, lsl #0
	sub x6, x7, x6
	sub x4, x4, x6
	lsl x6, x6, #2
	add x3, x3, x6
	movz x9, #0, lsl #0
	cbz x4, 220f
221:
	str w9, [x3, #0]
	add x3, x3, #4
	sub x4, x4, #1
	cbnz x4, 221b
220:
219:
29:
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
	ldr x28, [x19, #8040]
	ldr x19, [x19, #7968]
	ret
	.p2align 6









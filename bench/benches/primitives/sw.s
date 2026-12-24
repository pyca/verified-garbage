.text
.globl sw_cur
.p2align 6
sw_cur:
	dup v24.4s, w5
	movi v25.2d, #0
	movz x10, #4, lsl #0
20:
	movi v16.2d, #0
	movi v20.2d, #0
	movi v17.2d, #0
	movi v21.2d, #0
	movi v18.2d, #0
	movi v22.2d, #0
	movi v19.2d, #0
	movi v23.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1, #0]
	add x1, x1, #4
	add x6, x6, x2
	ldp q4, q5, [x6, #0]
	ldp q6, q7, [x6, #32]
	add v0.8h, v0.8h, v4.8h
	add v1.8h, v1.8h, v5.8h
	add v2.8h, v2.8h, v6.8h
	add v3.8h, v3.8h, v7.8h
	sub x7, x7, #1
	cbnz x7, 22b
	add v16.8h, v16.8h, v0.8h
	usra v20.8h, v0.8h, #8
	add v17.8h, v17.8h, v1.8h
	usra v21.8h, v1.8h, #8
	add v18.8h, v18.8h, v2.8h
	usra v22.8h, v2.8h, #8
	add v19.8h, v19.8h, v3.8h
	usra v23.8h, v3.8h, #8
	cbnz x8, 21b
	shl v0.8h, v20.8h, #8
	sub v0.8h, v16.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v17.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v18.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v19.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x0, x0, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6


.globl sw_wide
.p2align 6
sw_wide:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	movz x10, #2
20:
	movi v8.2d, #0
	movi v9.2d, #0
	movi v10.2d, #0
	movi v11.2d, #0
	movi v12.2d, #0
	movi v13.2d, #0
	movi v14.2d, #0
	movi v15.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1, #0]
	add x1, x1, #4
	add x6, x6, x2
	ldp q24, q25, [x6, #0]
	ldp q26, q27, [x6, #32]
	ldp q28, q29, [x6, #64]
	ldp q30, q31, [x6, #96]
	add v0.8h, v0.8h, v24.8h
	add v1.8h, v1.8h, v25.8h
	add v2.8h, v2.8h, v26.8h
	add v3.8h, v3.8h, v27.8h
	add v4.8h, v4.8h, v28.8h
	add v5.8h, v5.8h, v29.8h
	add v6.8h, v6.8h, v30.8h
	add v7.8h, v7.8h, v31.8h
	sub x7, x7, #1
	cbnz x7, 22b
	add v8.8h, v8.8h, v0.8h
	usra v16.8h, v0.8h, #8
	add v9.8h, v9.8h, v1.8h
	usra v17.8h, v1.8h, #8
	add v10.8h, v10.8h, v2.8h
	usra v18.8h, v2.8h, #8
	add v11.8h, v11.8h, v3.8h
	usra v19.8h, v3.8h, #8
	add v12.8h, v12.8h, v4.8h
	usra v20.8h, v4.8h, #8
	add v13.8h, v13.8h, v5.8h
	usra v21.8h, v5.8h, #8
	add v14.8h, v14.8h, v6.8h
	usra v22.8h, v6.8h, #8
	add v15.8h, v15.8h, v7.8h
	usra v23.8h, v7.8h, #8
	cbnz x8, 21b
	dup v24.4s, w5
	movi v25.2d, #0
	shl v0.8h, v16.8h, #8
	sub v0.8h, v8.8h, v0.8h
	zip1 v1.8h, v0.8h, v16.8h
	zip2 v2.8h, v0.8h, v16.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v17.8h, #8
	sub v0.8h, v9.8h, v0.8h
	zip1 v1.8h, v0.8h, v17.8h
	zip2 v2.8h, v0.8h, v17.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v18.8h, #8
	sub v0.8h, v10.8h, v0.8h
	zip1 v1.8h, v0.8h, v18.8h
	zip2 v2.8h, v0.8h, v18.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v19.8h, #8
	sub v0.8h, v11.8h, v0.8h
	zip1 v1.8h, v0.8h, v19.8h
	zip2 v2.8h, v0.8h, v19.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	shl v0.8h, v20.8h, #8
	sub v0.8h, v12.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #256]
	stp q5, q6, [x0, #288]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v13.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #320]
	stp q5, q6, [x0, #352]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v14.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #384]
	stp q5, q6, [x0, #416]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v15.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #448]
	stp q5, q6, [x0, #480]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #128
	add x0, x0, #512
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret

.globl sw_pairs
.p2align 6
sw_pairs:
	dup v24.4s, w5
	movi v25.2d, #0
	movz x10, #4
	lsr x4, x4, #1
20:
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	lsr x8, x3, #1
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldp w6, w9, [x1], #8
	add x6, x6, x2
	add x9, x9, x2
	ldp q4, q5, [x6]
	ldp q6, q7, [x6, #32]
	ldp q26, q27, [x9]
	ldp q28, q29, [x9, #32]
	add v4.8h, v4.8h, v26.8h
	add v0.8h, v0.8h, v4.8h
	add v5.8h, v5.8h, v27.8h
	add v1.8h, v1.8h, v5.8h
	add v6.8h, v6.8h, v28.8h
	add v2.8h, v2.8h, v6.8h
	add v7.8h, v7.8h, v29.8h
	add v3.8h, v3.8h, v7.8h
	sub x7, x7, #1
	cbnz x7, 22b
	add v16.8h, v16.8h, v0.8h
	usra v20.8h, v0.8h, #8
	add v17.8h, v17.8h, v1.8h
	usra v21.8h, v1.8h, #8
	add v18.8h, v18.8h, v2.8h
	usra v22.8h, v2.8h, #8
	add v19.8h, v19.8h, v3.8h
	usra v23.8h, v3.8h, #8
	cbnz x8, 21b
	tbz x3, #0, 23f
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q0, q1, [x6]
	ldp q2, q3, [x6, #32]
	add v16.8h, v16.8h, v0.8h
	usra v20.8h, v0.8h, #8
	add v17.8h, v17.8h, v1.8h
	usra v21.8h, v1.8h, #8
	add v18.8h, v18.8h, v2.8h
	usra v22.8h, v2.8h, #8
	add v19.8h, v19.8h, v3.8h
	usra v23.8h, v3.8h, #8
23:
	shl v0.8h, v20.8h, #8
	sub v0.8h, v16.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v17.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v18.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v19.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x0, x0, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret

.globl sw_nib
.p2align 6
sw_nib:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #17
	movz x10, #2
20:
	add x8, x3, #0
	mov x11, x0
	mov x12, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v8.2d, #0
	movi v9.2d, #0
	movi v10.2d, #0
	movi v11.2d, #0
	movi v12.2d, #0
	movi v13.2d, #0
	movi v14.2d, #0
	movi v15.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q16, q17, [x6, #0]
	ldp q18, q19, [x6, #32]
	ldp q20, q21, [x6, #64]
	ldp q22, q23, [x6, #96]
	add v0.16b, v0.16b, v16.16b
	usra v8.16b, v16.16b, #4
	add v1.16b, v1.16b, v17.16b
	usra v9.16b, v17.16b, #4
	add v2.16b, v2.16b, v18.16b
	usra v10.16b, v18.16b, #4
	add v3.16b, v3.16b, v19.16b
	usra v11.16b, v19.16b, #4
	add v4.16b, v4.16b, v20.16b
	usra v12.16b, v20.16b, #4
	add v5.16b, v5.16b, v21.16b
	usra v13.16b, v21.16b, #4
	add v6.16b, v6.16b, v22.16b
	usra v14.16b, v22.16b, #4
	add v7.16b, v7.16b, v23.16b
	usra v15.16b, v23.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	mov x11, x0
	add x13, x0, #1024
	shl v24.16b, v8.16b, #4
	sub v0.16b, v0.16b, v24.16b
	cbz x12, 1f
	ldp q26, q27, [x11]
	uaddw v26.8h, v26.8h, v0.8b
	uaddw2 v27.8h, v27.8h, v0.16b
	b 2f
1:	ushll v26.8h, v0.8b, #0
	ushll2 v27.8h, v0.16b, #0
2:	stp q26, q27, [x11], #32
	cbz x12, 1f
	ldp q26, q27, [x13]
	uaddw v26.8h, v26.8h, v8.8b
	uaddw2 v27.8h, v27.8h, v8.16b
	b 2f
1:	ushll v26.8h, v8.8b, #0
	ushll2 v27.8h, v8.16b, #0
2:	stp q26, q27, [x13], #32
	shl v24.16b, v9.16b, #4
	sub v1.16b, v1.16b, v24.16b
	cbz x12, 1f
	ldp q26, q27, [x11]
	uaddw v26.8h, v26.8h, v1.8b
	uaddw2 v27.8h, v27.8h, v1.16b
	b 2f
1:	ushll v26.8h, v1.8b, #0
	ushll2 v27.8h, v1.16b, #0
2:	stp q26, q27, [x11], #32
	cbz x12, 1f
	ldp q26, q27, [x13]
	uaddw v26.8h, v26.8h, v9.8b
	uaddw2 v27.8h, v27.8h, v9.16b
	b 2f
1:	ushll v26.8h, v9.8b, #0
	ushll2 v27.8h, v9.16b, #0
2:	stp q26, q27, [x13], #32
	shl v24.16b, v10.16b, #4
	sub v2.16b, v2.16b, v24.16b
	cbz x12, 1f
	ldp q26, q27, [x11]
	uaddw v26.8h, v26.8h, v2.8b
	uaddw2 v27.8h, v27.8h, v2.16b
	b 2f
1:	ushll v26.8h, v2.8b, #0
	ushll2 v27.8h, v2.16b, #0
2:	stp q26, q27, [x11], #32
	cbz x12, 1f
	ldp q26, q27, [x13]
	uaddw v26.8h, v26.8h, v10.8b
	uaddw2 v27.8h, v27.8h, v10.16b
	b 2f
1:	ushll v26.8h, v10.8b, #0
	ushll2 v27.8h, v10.16b, #0
2:	stp q26, q27, [x13], #32
	shl v24.16b, v11.16b, #4
	sub v3.16b, v3.16b, v24.16b
	cbz x12, 1f
	ldp q26, q27, [x11]
	uaddw v26.8h, v26.8h, v3.8b
	uaddw2 v27.8h, v27.8h, v3.16b
	b 2f
1:	ushll v26.8h, v3.8b, #0
	ushll2 v27.8h, v3.16b, #0
2:	stp q26, q27, [x11], #32
	cbz x12, 1f
	ldp q26, q27, [x13]
	uaddw v26.8h, v26.8h, v11.8b
	uaddw2 v27.8h, v27.8h, v11.16b
	b 2f
1:	ushll v26.8h, v11.8b, #0
	ushll2 v27.8h, v11.16b, #0
2:	stp q26, q27, [x13], #32
	shl v24.16b, v12.16b, #4
	sub v4.16b, v4.16b, v24.16b
	cbz x12, 1f
	ldp q26, q27, [x11]
	uaddw v26.8h, v26.8h, v4.8b
	uaddw2 v27.8h, v27.8h, v4.16b
	b 2f
1:	ushll v26.8h, v4.8b, #0
	ushll2 v27.8h, v4.16b, #0
2:	stp q26, q27, [x11], #32
	cbz x12, 1f
	ldp q26, q27, [x13]
	uaddw v26.8h, v26.8h, v12.8b
	uaddw2 v27.8h, v27.8h, v12.16b
	b 2f
1:	ushll v26.8h, v12.8b, #0
	ushll2 v27.8h, v12.16b, #0
2:	stp q26, q27, [x13], #32
	shl v24.16b, v13.16b, #4
	sub v5.16b, v5.16b, v24.16b
	cbz x12, 1f
	ldp q26, q27, [x11]
	uaddw v26.8h, v26.8h, v5.8b
	uaddw2 v27.8h, v27.8h, v5.16b
	b 2f
1:	ushll v26.8h, v5.8b, #0
	ushll2 v27.8h, v5.16b, #0
2:	stp q26, q27, [x11], #32
	cbz x12, 1f
	ldp q26, q27, [x13]
	uaddw v26.8h, v26.8h, v13.8b
	uaddw2 v27.8h, v27.8h, v13.16b
	b 2f
1:	ushll v26.8h, v13.8b, #0
	ushll2 v27.8h, v13.16b, #0
2:	stp q26, q27, [x13], #32
	shl v24.16b, v14.16b, #4
	sub v6.16b, v6.16b, v24.16b
	cbz x12, 1f
	ldp q26, q27, [x11]
	uaddw v26.8h, v26.8h, v6.8b
	uaddw2 v27.8h, v27.8h, v6.16b
	b 2f
1:	ushll v26.8h, v6.8b, #0
	ushll2 v27.8h, v6.16b, #0
2:	stp q26, q27, [x11], #32
	cbz x12, 1f
	ldp q26, q27, [x13]
	uaddw v26.8h, v26.8h, v14.8b
	uaddw2 v27.8h, v27.8h, v14.16b
	b 2f
1:	ushll v26.8h, v14.8b, #0
	ushll2 v27.8h, v14.16b, #0
2:	stp q26, q27, [x13], #32
	shl v24.16b, v15.16b, #4
	sub v7.16b, v7.16b, v24.16b
	cbz x12, 1f
	ldp q26, q27, [x11]
	uaddw v26.8h, v26.8h, v7.8b
	uaddw2 v27.8h, v27.8h, v7.16b
	b 2f
1:	ushll v26.8h, v7.8b, #0
	ushll2 v27.8h, v7.16b, #0
2:	stp q26, q27, [x11], #32
	cbz x12, 1f
	ldp q26, q27, [x13]
	uaddw v26.8h, v26.8h, v15.8b
	uaddw2 v27.8h, v27.8h, v15.16b
	b 2f
1:	ushll v26.8h, v15.8b, #0
	ushll2 v27.8h, v15.16b, #0
2:	stp q26, q27, [x13], #32
	mov x12, #1
	cbnz x8, 21b
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #128
	add x0, x0, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret

.globl sw_loads
.p2align 6
sw_loads:
	dup v24.4s, w5
	movi v25.2d, #0
	movz x10, #4, lsl #0
20:
	movi v16.2d, #0
	movi v20.2d, #0
	movi v17.2d, #0
	movi v21.2d, #0
	movi v18.2d, #0
	movi v22.2d, #0
	movi v19.2d, #0
	movi v23.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1, #0]
	add x1, x1, #4
	add x6, x6, x2
	ldp q4, q5, [x6, #0]
	ldp q6, q7, [x6, #32]
	sub x7, x7, #1
	cbnz x7, 22b
	add v16.8h, v16.8h, v0.8h
	usra v20.8h, v0.8h, #8
	add v17.8h, v17.8h, v1.8h
	usra v21.8h, v1.8h, #8
	add v18.8h, v18.8h, v2.8h
	usra v22.8h, v2.8h, #8
	add v19.8h, v19.8h, v3.8h
	usra v23.8h, v3.8h, #8
	cbnz x8, 21b
	shl v0.8h, v20.8h, #8
	sub v0.8h, v16.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v17.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v18.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v19.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x0, x0, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6


.globl sw_adds
.p2align 6
sw_adds:
	dup v24.4s, w5
	movi v25.2d, #0
	movz x10, #4, lsl #0
20:
	movi v16.2d, #0
	movi v20.2d, #0
	movi v17.2d, #0
	movi v21.2d, #0
	movi v18.2d, #0
	movi v22.2d, #0
	movi v19.2d, #0
	movi v23.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1, #0]
	add x1, x1, #4
	add x6, x6, x2
	add v0.8h, v0.8h, v4.8h
	add v1.8h, v1.8h, v5.8h
	add v2.8h, v2.8h, v6.8h
	add v3.8h, v3.8h, v7.8h
	sub x7, x7, #1
	cbnz x7, 22b
	add v16.8h, v16.8h, v0.8h
	usra v20.8h, v0.8h, #8
	add v17.8h, v17.8h, v1.8h
	usra v21.8h, v1.8h, #8
	add v18.8h, v18.8h, v2.8h
	usra v22.8h, v2.8h, #8
	add v19.8h, v19.8h, v3.8h
	usra v23.8h, v3.8h, #8
	cbnz x8, 21b
	shl v0.8h, v20.8h, #8
	sub v0.8h, v16.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v17.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v18.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v19.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x0, x0, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6


.globl sw_n32
.p2align 6
sw_n32:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #17
	movz x10, #8
	mov x12, x0
	add x13, x0, #512
20:
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q4, q5, [x6, #0]
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	shl v4.16b, v2.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v24.8h, v24.8h, v0.8b
	uaddw2 v25.8h, v25.8h, v0.16b
	uaddw v28.8h, v28.8h, v2.8b
	uaddw2 v29.8h, v29.8h, v2.16b
	shl v4.16b, v3.16b, #4
	sub v1.16b, v1.16b, v4.16b
	uaddw v26.8h, v26.8h, v1.8b
	uaddw2 v27.8h, v27.8h, v1.16b
	uaddw v30.8h, v30.8h, v3.8b
	uaddw2 v31.8h, v31.8h, v3.16b
	cbnz x8, 21b
	stp q24, q25, [x12, #0]
	stp q26, q27, [x12, #32]
	add x12, x12, #64
	stp q28, q29, [x13, #0]
	stp q30, q31, [x13, #32]
	add x13, x13, #64
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #32
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret

.globl sw_n32u
.p2align 6
sw_n32u:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #17
	movz x10, #8
	mov x12, x0
	add x13, x0, #512
20:
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
	tbz x7, #0, 23f
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q4, q5, [x6, #0]
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #1
	cbz x7, 24f
23:
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q4, q5, [x6, #0]
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q4, q5, [x6, #0]
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #2
	cbnz x7, 23b
24:
	shl v4.16b, v2.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v24.8h, v24.8h, v0.8b
	uaddw2 v25.8h, v25.8h, v0.16b
	uaddw v28.8h, v28.8h, v2.8b
	uaddw2 v29.8h, v29.8h, v2.16b
	shl v4.16b, v3.16b, #4
	sub v1.16b, v1.16b, v4.16b
	uaddw v26.8h, v26.8h, v1.8b
	uaddw2 v27.8h, v27.8h, v1.16b
	uaddw v30.8h, v30.8h, v3.8b
	uaddw2 v31.8h, v31.8h, v3.16b
	cbnz x8, 21b
	stp q24, q25, [x12, #0]
	stp q26, q27, [x12, #32]
	add x12, x12, #64
	stp q28, q29, [x13, #0]
	stp q30, q31, [x13, #32]
	add x13, x13, #64
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #32
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret

.globl sw_n64
.p2align 6
sw_n64:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #17
	movz x10, #4
	mov x12, x0
	add x13, x0, #512
20:
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q8, q9, [x6, #0]
	ldp q10, q11, [x6, #32]
	add v0.16b, v0.16b, v8.16b
	usra v4.16b, v8.16b, #4
	add v1.16b, v1.16b, v9.16b
	usra v5.16b, v9.16b, #4
	add v2.16b, v2.16b, v10.16b
	usra v6.16b, v10.16b, #4
	add v3.16b, v3.16b, v11.16b
	usra v7.16b, v11.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	shl v8.16b, v4.16b, #4
	sub v0.16b, v0.16b, v8.16b
	uaddw v16.8h, v16.8h, v0.8b
	uaddw2 v17.8h, v17.8h, v0.16b
	uaddw v24.8h, v24.8h, v4.8b
	uaddw2 v25.8h, v25.8h, v4.16b
	shl v8.16b, v5.16b, #4
	sub v1.16b, v1.16b, v8.16b
	uaddw v18.8h, v18.8h, v1.8b
	uaddw2 v19.8h, v19.8h, v1.16b
	uaddw v26.8h, v26.8h, v5.8b
	uaddw2 v27.8h, v27.8h, v5.16b
	shl v8.16b, v6.16b, #4
	sub v2.16b, v2.16b, v8.16b
	uaddw v20.8h, v20.8h, v2.8b
	uaddw2 v21.8h, v21.8h, v2.16b
	uaddw v28.8h, v28.8h, v6.8b
	uaddw2 v29.8h, v29.8h, v6.16b
	shl v8.16b, v7.16b, #4
	sub v3.16b, v3.16b, v8.16b
	uaddw v22.8h, v22.8h, v3.8b
	uaddw2 v23.8h, v23.8h, v3.16b
	uaddw v30.8h, v30.8h, v7.8b
	uaddw2 v31.8h, v31.8h, v7.16b
	cbnz x8, 21b
	stp q16, q17, [x12, #0]
	stp q18, q19, [x12, #32]
	stp q20, q21, [x12, #64]
	stp q22, q23, [x12, #96]
	add x12, x12, #128
	stp q24, q25, [x13, #0]
	stp q26, q27, [x13, #32]
	stp q28, q29, [x13, #64]
	stp q30, q31, [x13, #96]
	add x13, x13, #128
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret

.globl sw_n64u
.p2align 6
sw_n64u:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #17
	movz x10, #4
	mov x12, x0
	add x13, x0, #512
20:
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
	tbz x7, #0, 23f
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q8, q9, [x6, #0]
	ldp q10, q11, [x6, #32]
	add v0.16b, v0.16b, v8.16b
	usra v4.16b, v8.16b, #4
	add v1.16b, v1.16b, v9.16b
	usra v5.16b, v9.16b, #4
	add v2.16b, v2.16b, v10.16b
	usra v6.16b, v10.16b, #4
	add v3.16b, v3.16b, v11.16b
	usra v7.16b, v11.16b, #4
	sub x7, x7, #1
	cbz x7, 24f
23:
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q8, q9, [x6, #0]
	ldp q10, q11, [x6, #32]
	add v0.16b, v0.16b, v8.16b
	usra v4.16b, v8.16b, #4
	add v1.16b, v1.16b, v9.16b
	usra v5.16b, v9.16b, #4
	add v2.16b, v2.16b, v10.16b
	usra v6.16b, v10.16b, #4
	add v3.16b, v3.16b, v11.16b
	usra v7.16b, v11.16b, #4
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q8, q9, [x6, #0]
	ldp q10, q11, [x6, #32]
	add v0.16b, v0.16b, v8.16b
	usra v4.16b, v8.16b, #4
	add v1.16b, v1.16b, v9.16b
	usra v5.16b, v9.16b, #4
	add v2.16b, v2.16b, v10.16b
	usra v6.16b, v10.16b, #4
	add v3.16b, v3.16b, v11.16b
	usra v7.16b, v11.16b, #4
	sub x7, x7, #2
	cbnz x7, 23b
24:
	shl v8.16b, v4.16b, #4
	sub v0.16b, v0.16b, v8.16b
	uaddw v16.8h, v16.8h, v0.8b
	uaddw2 v17.8h, v17.8h, v0.16b
	uaddw v24.8h, v24.8h, v4.8b
	uaddw2 v25.8h, v25.8h, v4.16b
	shl v8.16b, v5.16b, #4
	sub v1.16b, v1.16b, v8.16b
	uaddw v18.8h, v18.8h, v1.8b
	uaddw2 v19.8h, v19.8h, v1.16b
	uaddw v26.8h, v26.8h, v5.8b
	uaddw2 v27.8h, v27.8h, v5.16b
	shl v8.16b, v6.16b, #4
	sub v2.16b, v2.16b, v8.16b
	uaddw v20.8h, v20.8h, v2.8b
	uaddw2 v21.8h, v21.8h, v2.16b
	uaddw v28.8h, v28.8h, v6.8b
	uaddw2 v29.8h, v29.8h, v6.16b
	shl v8.16b, v7.16b, #4
	sub v3.16b, v3.16b, v8.16b
	uaddw v22.8h, v22.8h, v3.8b
	uaddw2 v23.8h, v23.8h, v3.16b
	uaddw v30.8h, v30.8h, v7.8b
	uaddw2 v31.8h, v31.8h, v7.16b
	cbnz x8, 21b
	stp q16, q17, [x12, #0]
	stp q18, q19, [x12, #32]
	stp q20, q21, [x12, #64]
	stp q22, q23, [x12, #96]
	add x12, x12, #128
	stp q24, q25, [x13, #0]
	stp q26, q27, [x13, #32]
	stp q28, q29, [x13, #64]
	stp q30, q31, [x13, #96]
	add x13, x13, #128
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret

.globl sw_p32
.p2align 6
sw_p32:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #36
	movz x10, #8
	mov x12, x0
	add x13, x0, #512
20:
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
	tbz x7, #0, 23f
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q4, q5, [x6, #0]
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #1
	cbz x7, 24f
23:
	ldp w6, w9, [x1], #8
	add x6, x6, x2
	add x9, x9, x2
	ldp q4, q5, [x6, #0]
	ldp q6, q7, [x9, #0]
	add v4.16b, v4.16b, v6.16b
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v5.16b, v5.16b, v7.16b
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #2
	cbnz x7, 23b
24:
	shl v4.16b, v2.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v24.8h, v24.8h, v0.8b
	uaddw2 v25.8h, v25.8h, v0.16b
	uaddw v28.8h, v28.8h, v2.8b
	uaddw2 v29.8h, v29.8h, v2.16b
	shl v4.16b, v3.16b, #4
	sub v1.16b, v1.16b, v4.16b
	uaddw v26.8h, v26.8h, v1.8b
	uaddw2 v27.8h, v27.8h, v1.16b
	uaddw v30.8h, v30.8h, v3.8b
	uaddw2 v31.8h, v31.8h, v3.16b
	cbnz x8, 21b
	stp q24, q25, [x12, #0]
	stp q26, q27, [x12, #32]
	add x12, x12, #64
	stp q28, q29, [x13, #0]
	stp q30, q31, [x13, #32]
	add x13, x13, #64
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #32
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret

.globl sw_cur_ldr
.p2align 6
sw_cur_ldr:
	dup v24.4s, w5
	movi v25.2d, #0
	movz x10, #4, lsl #0
20:
	movi v16.2d, #0
	movi v20.2d, #0
	movi v17.2d, #0
	movi v21.2d, #0
	movi v18.2d, #0
	movi v22.2d, #0
	movi v19.2d, #0
	movi v23.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1, #0]
	add x1, x1, #4
	add x6, x6, x2
	ldr q4, [x6, #0]
	ldr q5, [x6, #16]
	ldr q6, [x6, #32]
	ldr q7, [x6, #48]
	add v0.8h, v0.8h, v4.8h
	add v1.8h, v1.8h, v5.8h
	add v2.8h, v2.8h, v6.8h
	add v3.8h, v3.8h, v7.8h
	sub x7, x7, #1
	cbnz x7, 22b
	add v16.8h, v16.8h, v0.8h
	usra v20.8h, v0.8h, #8
	add v17.8h, v17.8h, v1.8h
	usra v21.8h, v1.8h, #8
	add v18.8h, v18.8h, v2.8h
	usra v22.8h, v2.8h, #8
	add v19.8h, v19.8h, v3.8h
	usra v23.8h, v3.8h, #8
	cbnz x8, 21b
	shl v0.8h, v20.8h, #8
	sub v0.8h, v16.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v17.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v18.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v19.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x0, x0, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6




.globl sw_cur_ld1
.p2align 6
sw_cur_ld1:
	dup v24.4s, w5
	movi v25.2d, #0
	movz x10, #4, lsl #0
20:
	movi v16.2d, #0
	movi v20.2d, #0
	movi v17.2d, #0
	movi v21.2d, #0
	movi v18.2d, #0
	movi v22.2d, #0
	movi v19.2d, #0
	movi v23.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1, #0]
	add x1, x1, #4
	add x6, x6, x2
	ld1 {v4.16b, v5.16b, v6.16b, v7.16b}, [x6]
	add v0.8h, v0.8h, v4.8h
	add v1.8h, v1.8h, v5.8h
	add v2.8h, v2.8h, v6.8h
	add v3.8h, v3.8h, v7.8h
	sub x7, x7, #1
	cbnz x7, 22b
	add v16.8h, v16.8h, v0.8h
	usra v20.8h, v0.8h, #8
	add v17.8h, v17.8h, v1.8h
	usra v21.8h, v1.8h, #8
	add v18.8h, v18.8h, v2.8h
	usra v22.8h, v2.8h, #8
	add v19.8h, v19.8h, v3.8h
	usra v23.8h, v3.8h, #8
	cbnz x8, 21b
	shl v0.8h, v20.8h, #8
	sub v0.8h, v16.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v17.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v18.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v19.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x0, x0, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6




.globl sw_n32_ldr
.p2align 6
sw_n32_ldr:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #17
	movz x10, #8
	mov x12, x0
	add x13, x0, #512
20:
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1], #4
	add x6, x6, x2
	ldr q4, [x6, #0]
	ldr q5, [x6, #16]
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	shl v4.16b, v2.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v24.8h, v24.8h, v0.8b
	uaddw2 v25.8h, v25.8h, v0.16b
	uaddw v28.8h, v28.8h, v2.8b
	uaddw2 v29.8h, v29.8h, v2.16b
	shl v4.16b, v3.16b, #4
	sub v1.16b, v1.16b, v4.16b
	uaddw v26.8h, v26.8h, v1.8b
	uaddw2 v27.8h, v27.8h, v1.16b
	uaddw v30.8h, v30.8h, v3.8b
	uaddw2 v31.8h, v31.8h, v3.16b
	cbnz x8, 21b
	stp q24, q25, [x12, #0]
	stp q26, q27, [x12, #32]
	add x12, x12, #64
	stp q28, q29, [x13, #0]
	stp q30, q31, [x13, #32]
	add x13, x13, #64
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #32
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret



.globl sw_n64_ldr
.p2align 6
sw_n64_ldr:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #17
	movz x10, #4
	mov x12, x0
	add x13, x0, #512
20:
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1], #4
	add x6, x6, x2
	ldr q8, [x6, #0]
	ldr q9, [x6, #16]
	ldr q10, [x6, #32]
	ldr q11, [x6, #48]
	add v0.16b, v0.16b, v8.16b
	usra v4.16b, v8.16b, #4
	add v1.16b, v1.16b, v9.16b
	usra v5.16b, v9.16b, #4
	add v2.16b, v2.16b, v10.16b
	usra v6.16b, v10.16b, #4
	add v3.16b, v3.16b, v11.16b
	usra v7.16b, v11.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	shl v8.16b, v4.16b, #4
	sub v0.16b, v0.16b, v8.16b
	uaddw v16.8h, v16.8h, v0.8b
	uaddw2 v17.8h, v17.8h, v0.16b
	uaddw v24.8h, v24.8h, v4.8b
	uaddw2 v25.8h, v25.8h, v4.16b
	shl v8.16b, v5.16b, #4
	sub v1.16b, v1.16b, v8.16b
	uaddw v18.8h, v18.8h, v1.8b
	uaddw2 v19.8h, v19.8h, v1.16b
	uaddw v26.8h, v26.8h, v5.8b
	uaddw2 v27.8h, v27.8h, v5.16b
	shl v8.16b, v6.16b, #4
	sub v2.16b, v2.16b, v8.16b
	uaddw v20.8h, v20.8h, v2.8b
	uaddw2 v21.8h, v21.8h, v2.16b
	uaddw v28.8h, v28.8h, v6.8b
	uaddw2 v29.8h, v29.8h, v6.16b
	shl v8.16b, v7.16b, #4
	sub v3.16b, v3.16b, v8.16b
	uaddw v22.8h, v22.8h, v3.8b
	uaddw2 v23.8h, v23.8h, v3.16b
	uaddw v30.8h, v30.8h, v7.8b
	uaddw2 v31.8h, v31.8h, v7.16b
	cbnz x8, 21b
	stp q16, q17, [x12, #0]
	stp q18, q19, [x12, #32]
	stp q20, q21, [x12, #64]
	stp q22, q23, [x12, #96]
	add x12, x12, #128
	stp q24, q25, [x13, #0]
	stp q26, q27, [x13, #32]
	stp q28, q29, [x13, #64]
	stp q30, q31, [x13, #96]
	add x13, x13, #128
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret



.globl sw_n64_ld1
.p2align 6
sw_n64_ld1:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #17
	movz x10, #4
	mov x12, x0
	add x13, x0, #512
20:
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1], #4
	add x6, x6, x2
	ld1 {v8.16b, v9.16b, v10.16b, v11.16b}, [x6]
	add v0.16b, v0.16b, v8.16b
	usra v4.16b, v8.16b, #4
	add v1.16b, v1.16b, v9.16b
	usra v5.16b, v9.16b, #4
	add v2.16b, v2.16b, v10.16b
	usra v6.16b, v10.16b, #4
	add v3.16b, v3.16b, v11.16b
	usra v7.16b, v11.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	shl v8.16b, v4.16b, #4
	sub v0.16b, v0.16b, v8.16b
	uaddw v16.8h, v16.8h, v0.8b
	uaddw2 v17.8h, v17.8h, v0.16b
	uaddw v24.8h, v24.8h, v4.8b
	uaddw2 v25.8h, v25.8h, v4.16b
	shl v8.16b, v5.16b, #4
	sub v1.16b, v1.16b, v8.16b
	uaddw v18.8h, v18.8h, v1.8b
	uaddw2 v19.8h, v19.8h, v1.16b
	uaddw v26.8h, v26.8h, v5.8b
	uaddw2 v27.8h, v27.8h, v5.16b
	shl v8.16b, v6.16b, #4
	sub v2.16b, v2.16b, v8.16b
	uaddw v20.8h, v20.8h, v2.8b
	uaddw2 v21.8h, v21.8h, v2.16b
	uaddw v28.8h, v28.8h, v6.8b
	uaddw2 v29.8h, v29.8h, v6.16b
	shl v8.16b, v7.16b, #4
	sub v3.16b, v3.16b, v8.16b
	uaddw v22.8h, v22.8h, v3.8b
	uaddw2 v23.8h, v23.8h, v3.16b
	uaddw v30.8h, v30.8h, v7.8b
	uaddw2 v31.8h, v31.8h, v7.16b
	cbnz x8, 21b
	stp q16, q17, [x12, #0]
	stp q18, q19, [x12, #32]
	stp q20, q21, [x12, #64]
	stp q22, q23, [x12, #96]
	add x12, x12, #128
	stp q24, q25, [x13, #0]
	stp q26, q27, [x13, #32]
	stp q28, q29, [x13, #64]
	stp q30, q31, [x13, #96]
	add x13, x13, #128
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret



.globl sw_p32_ldr
.p2align 6
sw_p32_ldr:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #36
	movz x10, #8
	mov x12, x0
	add x13, x0, #512
20:
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
	tbz x7, #0, 23f
	ldr w6, [x1], #4
	add x6, x6, x2
	ldr q4, [x6, #0]
	ldr q5, [x6, #16]
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #1
	cbz x7, 24f
23:
	ldp w6, w9, [x1], #8
	add x6, x6, x2
	add x9, x9, x2
	ldr q4, [x6, #0]
	ldr q5, [x6, #16]
	ldr q6, [x9, #0]
	ldr q7, [x9, #16]
	add v4.16b, v4.16b, v6.16b
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v5.16b, v5.16b, v7.16b
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #2
	cbnz x7, 23b
24:
	shl v4.16b, v2.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v24.8h, v24.8h, v0.8b
	uaddw2 v25.8h, v25.8h, v0.16b
	uaddw v28.8h, v28.8h, v2.8b
	uaddw2 v29.8h, v29.8h, v2.16b
	shl v4.16b, v3.16b, #4
	sub v1.16b, v1.16b, v4.16b
	uaddw v26.8h, v26.8h, v1.8b
	uaddw2 v27.8h, v27.8h, v1.16b
	uaddw v30.8h, v30.8h, v3.8b
	uaddw2 v31.8h, v31.8h, v3.16b
	cbnz x8, 21b
	stp q24, q25, [x12, #0]
	stp q26, q27, [x12, #32]
	add x12, x12, #64
	stp q28, q29, [x13, #0]
	stp q30, q31, [x13, #32]
	add x13, x13, #64
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #32
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret



.globl sw_loads_ldr
.p2align 6
sw_loads_ldr:
	dup v24.4s, w5
	movi v25.2d, #0
	movz x10, #4, lsl #0
20:
	movi v16.2d, #0
	movi v20.2d, #0
	movi v17.2d, #0
	movi v21.2d, #0
	movi v18.2d, #0
	movi v22.2d, #0
	movi v19.2d, #0
	movi v23.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1, #0]
	add x1, x1, #4
	add x6, x6, x2
	ldr q4, [x6, #0]
	ldr q5, [x6, #16]
	ldr q6, [x6, #32]
	ldr q7, [x6, #48]
	sub x7, x7, #1
	cbnz x7, 22b
	add v16.8h, v16.8h, v0.8h
	usra v20.8h, v0.8h, #8
	add v17.8h, v17.8h, v1.8h
	usra v21.8h, v1.8h, #8
	add v18.8h, v18.8h, v2.8h
	usra v22.8h, v2.8h, #8
	add v19.8h, v19.8h, v3.8h
	usra v23.8h, v3.8h, #8
	cbnz x8, 21b
	shl v0.8h, v20.8h, #8
	sub v0.8h, v16.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v17.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v18.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v19.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x0, x0, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6




.globl sw_n32g
.p2align 6
sw_n32g:
	sub sp, sp, #64
	stp d8, d9, [sp]
	stp d10, d11, [sp, #16]
	stp d12, d13, [sp, #32]
	stp d14, d15, [sp, #48]
	mov x4, #36
	movz x10, #8
	mov x12, x0
	add x13, x0, #512
20:
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1], #4
	add x6, x6, x2
	ldp q4, q5, [x6, #0]
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	shl v4.16b, v2.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v24.8h, v24.8h, v0.8b
	uaddw2 v25.8h, v25.8h, v0.16b
	uaddw v28.8h, v28.8h, v2.8b
	uaddw2 v29.8h, v29.8h, v2.16b
	shl v4.16b, v3.16b, #4
	sub v1.16b, v1.16b, v4.16b
	uaddw v26.8h, v26.8h, v1.8b
	uaddw2 v27.8h, v27.8h, v1.16b
	uaddw v30.8h, v30.8h, v3.8b
	uaddw2 v31.8h, v31.8h, v3.16b
	cbnz x8, 21b
	stp q24, q25, [x12, #0]
	stp q26, q27, [x12, #32]
	add x12, x12, #64
	stp q28, q29, [x13, #0]
	stp q30, q31, [x13, #32]
	add x13, x13, #64
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #32
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d8, d9, [sp]
	ldp d10, d11, [sp, #16]
	ldp d12, d13, [sp, #32]
	ldp d14, d15, [sp, #48]
	add sp, sp, #64
	ret


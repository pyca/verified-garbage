.text
.p2align 6
.globl mb_w_ours
mb_w_ours:
	movz w9, #4096, lsl #0
	dup v24.4s, w9
	movi v25.2d, #0
	add x11, x0, #1024
	movz x10, #8, lsl #0
20:
	ldp q16, q17, [x5, #0]
	ldp q18, q19, [x5, #32]
	mov v20.16b, v16.16b
	mov v21.16b, v17.16b
	mov v22.16b, v18.16b
	mov v23.16b, v19.16b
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
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	shl v4.16b, v2.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v16.8h, v16.8h, v0.8b
	uaddw2 v17.8h, v17.8h, v0.16b
	uaddw v20.8h, v20.8h, v2.8b
	uaddw2 v21.8h, v21.8h, v2.16b
	shl v4.16b, v3.16b, #4
	sub v1.16b, v1.16b, v4.16b
	uaddw v18.8h, v18.8h, v1.8b
	uaddw2 v19.8h, v19.8h, v1.16b
	uaddw v22.8h, v22.8h, v3.8b
	uaddw2 v23.8h, v23.8h, v3.16b
	cbnz x8, 21b
	zip1 v4.8h, v16.8h, v25.8h
	zip2 v5.8h, v16.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x0, #0]
	zip1 v4.8h, v17.8h, v25.8h
	zip2 v5.8h, v17.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x0, #32]
	zip1 v4.8h, v18.8h, v25.8h
	zip2 v5.8h, v18.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x0, #64]
	zip1 v4.8h, v19.8h, v25.8h
	zip2 v5.8h, v19.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x0, #96]
	zip1 v4.8h, v20.8h, v25.8h
	zip2 v5.8h, v20.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x11, #0]
	zip1 v4.8h, v21.8h, v25.8h
	zip2 v5.8h, v21.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x11, #32]
	zip1 v4.8h, v22.8h, v25.8h
	zip2 v5.8h, v22.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x11, #64]
	zip1 v4.8h, v23.8h, v25.8h
	zip2 v5.8h, v23.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x11, #96]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #32
	add x5, x5, #64
	add x0, x0, #128
	add x11, x11, #128
	sub x10, x10, #1
	cbnz x10, 20b
	ret


.p2align 6
.globl mb_w_ours64
mb_w_ours64:
	stp d8,d9,[sp,#-32]!
	stp d10,d11,[sp,#16]
	add x11, x0, #1024
	movz x10, #4, lsl #0
20:
	ldp q16, q17, [x5, #0]
	ldp q18, q19, [x5, #32]
	ldp q20, q21, [x5, #64]
	ldp q22, q23, [x5, #96]
	mov v24.16b, v16.16b
	mov v25.16b, v17.16b
	mov v26.16b, v18.16b
	mov v27.16b, v19.16b
	mov v28.16b, v20.16b
	mov v29.16b, v21.16b
	mov v30.16b, v22.16b
	mov v31.16b, v23.16b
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
	subs x7, x7, #1
	b.ne 22b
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
	movz w9, #4096, lsl #0
	dup v9.4s, w9
	uxtl v4.4s, v16.4h
	uxtl2 v5.4s, v16.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x0, #0]
	uxtl v4.4s, v17.4h
	uxtl2 v5.4s, v17.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x0, #32]
	uxtl v4.4s, v18.4h
	uxtl2 v5.4s, v18.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x0, #64]
	uxtl v4.4s, v19.4h
	uxtl2 v5.4s, v19.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x0, #96]
	uxtl v4.4s, v20.4h
	uxtl2 v5.4s, v20.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x0, #128]
	uxtl v4.4s, v21.4h
	uxtl2 v5.4s, v21.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x0, #160]
	uxtl v4.4s, v22.4h
	uxtl2 v5.4s, v22.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x0, #192]
	uxtl v4.4s, v23.4h
	uxtl2 v5.4s, v23.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x0, #224]
	uxtl v4.4s, v24.4h
	uxtl2 v5.4s, v24.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x11, #0]
	uxtl v4.4s, v25.4h
	uxtl2 v5.4s, v25.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x11, #32]
	uxtl v4.4s, v26.4h
	uxtl2 v5.4s, v26.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x11, #64]
	uxtl v4.4s, v27.4h
	uxtl2 v5.4s, v27.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x11, #96]
	uxtl v4.4s, v28.4h
	uxtl2 v5.4s, v28.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x11, #128]
	uxtl v4.4s, v29.4h
	uxtl2 v5.4s, v29.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x11, #160]
	uxtl v4.4s, v30.4h
	uxtl2 v5.4s, v30.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x11, #192]
	uxtl v4.4s, v31.4h
	uxtl2 v5.4s, v31.8h
	sub v4.4s, v4.4s, v9.4s
	sub v5.4s, v5.4s, v9.4s
	stp q4, q5, [x11, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x5, x5, #128
	add x0, x0, #256
	add x11, x11, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ldp d10,d11,[sp,#16]
	ldp d8,d9,[sp],#32
	ret


.p2align 6
.globl mb_w_ours_sx
mb_w_ours_sx:
	add x11, x0, #1024
	movz x10, #8, lsl #0
20:
	ldp q16, q17, [x5, #0]
	ldp q18, q19, [x5, #32]
	mov v20.16b, v16.16b
	mov v21.16b, v17.16b
	mov v22.16b, v18.16b
	mov v23.16b, v19.16b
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
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	shl v4.16b, v2.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v16.8h, v16.8h, v0.8b
	uaddw2 v17.8h, v17.8h, v0.16b
	uaddw v20.8h, v20.8h, v2.8b
	uaddw2 v21.8h, v21.8h, v2.16b
	shl v4.16b, v3.16b, #4
	sub v1.16b, v1.16b, v4.16b
	uaddw v18.8h, v18.8h, v1.8b
	uaddw2 v19.8h, v19.8h, v1.16b
	uaddw v22.8h, v22.8h, v3.8b
	uaddw2 v23.8h, v23.8h, v3.16b
	cbnz x8, 21b
	sxtl v4.4s, v16.4h
	sxtl2 v5.4s, v16.8h
	stp q4, q5, [x0, #0]
	sxtl v4.4s, v17.4h
	sxtl2 v5.4s, v17.8h
	stp q4, q5, [x0, #32]
	sxtl v4.4s, v18.4h
	sxtl2 v5.4s, v18.8h
	stp q4, q5, [x0, #64]
	sxtl v4.4s, v19.4h
	sxtl2 v5.4s, v19.8h
	stp q4, q5, [x0, #96]
	sxtl v4.4s, v20.4h
	sxtl2 v5.4s, v20.8h
	stp q4, q5, [x11, #0]
	sxtl v4.4s, v21.4h
	sxtl2 v5.4s, v21.8h
	stp q4, q5, [x11, #32]
	sxtl v4.4s, v22.4h
	sxtl2 v5.4s, v22.8h
	stp q4, q5, [x11, #64]
	sxtl v4.4s, v23.4h
	sxtl2 v5.4s, v23.8h
	stp q4, q5, [x11, #96]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #32
	add x5, x5, #64
	add x0, x0, #128
	add x11, x11, #128
	sub x10, x10, #1
	cbnz x10, 20b
	ret


.p2align 6
.globl mb_w_ours64m
mb_w_ours64m:
	add x11, x0, #1024
	movz x10, #4, lsl #0
20:
	ldp q16, q17, [x5, #0]
	ldp q18, q19, [x5, #32]
	ldp q20, q21, [x5, #64]
	ldp q22, q23, [x5, #96]
	stp q16, q17, [x11, #0]
	stp q18, q19, [x11, #32]
	stp q20, q21, [x11, #64]
	stp q22, q23, [x11, #96]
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
	ldp q24, q25, [x6, #0]
	ldp q26, q27, [x6, #32]
	add v0.16b, v0.16b, v24.16b
	usra v4.16b, v24.16b, #4
	add v1.16b, v1.16b, v25.16b
	usra v5.16b, v25.16b, #4
	add v2.16b, v2.16b, v26.16b
	usra v6.16b, v26.16b, #4
	add v3.16b, v3.16b, v27.16b
	usra v7.16b, v27.16b, #4
	subs x7, x7, #1
	b.ne 22b
	ldp q24, q25, [x11, #0]
	ldp q26, q27, [x11, #32]
	ldp q28, q29, [x11, #64]
	ldp q30, q31, [x11, #96]
	uaddw v24.8h, v24.8h, v4.8b
	uaddw2 v25.8h, v25.8h, v4.16b
	shl v4.16b, v4.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v16.8h, v16.8h, v0.8b
	uaddw2 v17.8h, v17.8h, v0.16b
	uaddw v26.8h, v26.8h, v5.8b
	uaddw2 v27.8h, v27.8h, v5.16b
	shl v5.16b, v5.16b, #4
	sub v1.16b, v1.16b, v5.16b
	uaddw v18.8h, v18.8h, v1.8b
	uaddw2 v19.8h, v19.8h, v1.16b
	uaddw v28.8h, v28.8h, v6.8b
	uaddw2 v29.8h, v29.8h, v6.16b
	shl v6.16b, v6.16b, #4
	sub v2.16b, v2.16b, v6.16b
	uaddw v20.8h, v20.8h, v2.8b
	uaddw2 v21.8h, v21.8h, v2.16b
	uaddw v30.8h, v30.8h, v7.8b
	uaddw2 v31.8h, v31.8h, v7.16b
	shl v7.16b, v7.16b, #4
	sub v3.16b, v3.16b, v7.16b
	uaddw v22.8h, v22.8h, v3.8b
	uaddw2 v23.8h, v23.8h, v3.16b
	cbz x8, 23f
	stp q24, q25, [x11, #0]
	stp q26, q27, [x11, #32]
	stp q28, q29, [x11, #64]
	stp q30, q31, [x11, #96]
	b 21b
23:
	sxtl v0.4s, v24.4h
	sxtl2 v1.4s, v24.8h
	stp q0, q1, [x11, #0]
	sxtl v0.4s, v25.4h
	sxtl2 v1.4s, v25.8h
	stp q0, q1, [x11, #32]
	sxtl v0.4s, v26.4h
	sxtl2 v1.4s, v26.8h
	stp q0, q1, [x11, #64]
	sxtl v0.4s, v27.4h
	sxtl2 v1.4s, v27.8h
	stp q0, q1, [x11, #96]
	sxtl v0.4s, v28.4h
	sxtl2 v1.4s, v28.8h
	stp q0, q1, [x11, #128]
	sxtl v0.4s, v29.4h
	sxtl2 v1.4s, v29.8h
	stp q0, q1, [x11, #160]
	sxtl v0.4s, v30.4h
	sxtl2 v1.4s, v30.8h
	stp q0, q1, [x11, #192]
	sxtl v0.4s, v31.4h
	sxtl2 v1.4s, v31.8h
	stp q0, q1, [x11, #224]
	sxtl v0.4s, v16.4h
	sxtl2 v1.4s, v16.8h
	stp q0, q1, [x0, #0]
	sxtl v0.4s, v17.4h
	sxtl2 v1.4s, v17.8h
	stp q0, q1, [x0, #32]
	sxtl v0.4s, v18.4h
	sxtl2 v1.4s, v18.8h
	stp q0, q1, [x0, #64]
	sxtl v0.4s, v19.4h
	sxtl2 v1.4s, v19.8h
	stp q0, q1, [x0, #96]
	sxtl v0.4s, v20.4h
	sxtl2 v1.4s, v20.8h
	stp q0, q1, [x0, #128]
	sxtl v0.4s, v21.4h
	sxtl2 v1.4s, v21.8h
	stp q0, q1, [x0, #160]
	sxtl v0.4s, v22.4h
	sxtl2 v1.4s, v22.8h
	stp q0, q1, [x0, #192]
	sxtl v0.4s, v23.4h
	sxtl2 v1.4s, v23.8h
	stp q0, q1, [x0, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x5, x5, #128
	add x0, x0, #256
	add x11, x11, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret

.p2align 6
.globl mb_w_theirs
mb_w_theirs:
	stp d8,d9,[sp,#-64]!
	stp d10,d11,[sp,#16]
	stp d12,d13,[sp,#32]
	stp d14,d15,[sp,#48]
	stp x29,x30,[sp,#-16]!
	stp x19,x20,[sp,#-16]!
	stp x21,x22,[sp,#-16]!
	mov x19,x0
	mov x20,x1
	mov x21,x2
	mov x6,x19
	mov x7,x20
	mov x8,#0
	bl fastpq_dsa_small_product65_neon
	add x6,x19,#1024
	mov x7,x20
	mov x8,#4096
	bl fastpq_dsa_small_product65_neon
	ldp x21,x22,[sp],#16
	ldp x19,x20,[sp],#16
	ldp x29,x30,[sp],#16
	ldp d10,d11,[sp,#16]
	ldp d12,d13,[sp,#32]
	ldp d14,d15,[sp,#48]
	ldp d8,d9,[sp],#64
	ret

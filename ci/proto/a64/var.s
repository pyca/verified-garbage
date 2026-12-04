.text
.p2align 6
.global o4ldp
o4ldp:
	mov x9, #4
1:
	mov x11, x3
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
3:
	ldr w12, [x1], #4
	add x12, x12, x2
	ldp q4, q5, [x12, #0]
	ldp q6, q7, [x12, #32]
	add v0.16b, v0.16b, v4.16b
	add v1.16b, v1.16b, v5.16b
	add v2.16b, v2.16b, v6.16b
	add v3.16b, v3.16b, v7.16b
	sub x11, x11, #1
	cbnz x11, 3b
	str q0, [x0], #16
	str q1, [x0], #16
	str q2, [x0], #16
	str q3, [x0], #16
	sub x1, x1, x3, lsl #2
	add x2, x2, #64
	sub x9, x9, #1
	cbnz x9, 1b
	ret
.text
.p2align 6
.global o4ldr
o4ldr:
	mov x9, #4
1:
	mov x11, x3
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
3:
	ldr w12, [x1], #4
	add x12, x12, x2
	ldr q4, [x12, #0]
	ldr q5, [x12, #16]
	ldr q6, [x12, #32]
	ldr q7, [x12, #48]
	add v0.16b, v0.16b, v4.16b
	add v1.16b, v1.16b, v5.16b
	add v2.16b, v2.16b, v6.16b
	add v3.16b, v3.16b, v7.16b
	sub x11, x11, #1
	cbnz x11, 3b
	str q0, [x0], #16
	str q1, [x0], #16
	str q2, [x0], #16
	str q3, [x0], #16
	sub x1, x1, x3, lsl #2
	add x2, x2, #64
	sub x9, x9, #1
	cbnz x9, 1b
	ret
.text
.p2align 6
.global o4mix
o4mix:
	mov x9, #4
1:
	mov x11, x3
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
3:
	ldr w12, [x1], #4
	add x12, x12, x2
	ldr q4, [x12, #0]
	add v0.16b, v0.16b, v4.16b
	ldr q5, [x12, #16]
	add v1.16b, v1.16b, v5.16b
	ldr q6, [x12, #32]
	add v2.16b, v2.16b, v6.16b
	ldr q7, [x12, #48]
	add v3.16b, v3.16b, v7.16b
	sub x11, x11, #1
	cbnz x11, 3b
	str q0, [x0], #16
	str q1, [x0], #16
	str q2, [x0], #16
	str q3, [x0], #16
	sub x1, x1, x3, lsl #2
	add x2, x2, #64
	sub x9, x9, #1
	cbnz x9, 1b
	ret
.text
.p2align 6
.global o8ldp
o8ldp:
	mov x9, #2
1:
	mov x11, x3
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
3:
	ldr w12, [x1], #4
	add x12, x12, x2
	ldp q16, q17, [x12, #0]
	ldp q18, q19, [x12, #32]
	ldp q20, q21, [x12, #64]
	ldp q22, q23, [x12, #96]
	add v0.16b, v0.16b, v16.16b
	add v1.16b, v1.16b, v17.16b
	add v2.16b, v2.16b, v18.16b
	add v3.16b, v3.16b, v19.16b
	add v4.16b, v4.16b, v20.16b
	add v5.16b, v5.16b, v21.16b
	add v6.16b, v6.16b, v22.16b
	add v7.16b, v7.16b, v23.16b
	sub x11, x11, #1
	cbnz x11, 3b
	str q0, [x0], #16
	str q1, [x0], #16
	str q2, [x0], #16
	str q3, [x0], #16
	str q4, [x0], #16
	str q5, [x0], #16
	str q6, [x0], #16
	str q7, [x0], #16
	sub x1, x1, x3, lsl #2
	add x2, x2, #128
	sub x9, x9, #1
	cbnz x9, 1b
	ret
.text
.p2align 6
.global o8ldr
o8ldr:
	mov x9, #2
1:
	mov x11, x3
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
3:
	ldr w12, [x1], #4
	add x12, x12, x2
	ldr q16, [x12, #0]
	ldr q17, [x12, #16]
	ldr q18, [x12, #32]
	ldr q19, [x12, #48]
	ldr q20, [x12, #64]
	ldr q21, [x12, #80]
	ldr q22, [x12, #96]
	ldr q23, [x12, #112]
	add v0.16b, v0.16b, v16.16b
	add v1.16b, v1.16b, v17.16b
	add v2.16b, v2.16b, v18.16b
	add v3.16b, v3.16b, v19.16b
	add v4.16b, v4.16b, v20.16b
	add v5.16b, v5.16b, v21.16b
	add v6.16b, v6.16b, v22.16b
	add v7.16b, v7.16b, v23.16b
	sub x11, x11, #1
	cbnz x11, 3b
	str q0, [x0], #16
	str q1, [x0], #16
	str q2, [x0], #16
	str q3, [x0], #16
	str q4, [x0], #16
	str q5, [x0], #16
	str q6, [x0], #16
	str q7, [x0], #16
	sub x1, x1, x3, lsl #2
	add x2, x2, #128
	sub x9, x9, #1
	cbnz x9, 1b
	ret
.text
.p2align 6
.global o8mix
o8mix:
	mov x9, #2
1:
	mov x11, x3
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
3:
	ldr w12, [x1], #4
	add x12, x12, x2
	ldr q16, [x12, #0]
	add v0.16b, v0.16b, v16.16b
	ldr q17, [x12, #16]
	add v1.16b, v1.16b, v17.16b
	ldr q18, [x12, #32]
	add v2.16b, v2.16b, v18.16b
	ldr q19, [x12, #48]
	add v3.16b, v3.16b, v19.16b
	ldr q20, [x12, #64]
	add v4.16b, v4.16b, v20.16b
	ldr q21, [x12, #80]
	add v5.16b, v5.16b, v21.16b
	ldr q22, [x12, #96]
	add v6.16b, v6.16b, v22.16b
	ldr q23, [x12, #112]
	add v7.16b, v7.16b, v23.16b
	sub x11, x11, #1
	cbnz x11, 3b
	str q0, [x0], #16
	str q1, [x0], #16
	str q2, [x0], #16
	str q3, [x0], #16
	str q4, [x0], #16
	str q5, [x0], #16
	str q6, [x0], #16
	str q7, [x0], #16
	sub x1, x1, x3, lsl #2
	add x2, x2, #128
	sub x9, x9, #1
	cbnz x9, 1b
	ret
.text
.p2align 6
.global o16mix1
o16mix1:
	mov x9, #1
1:
	mov x11, x3
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
3:
	ldr w12, [x1], #4
	add x12, x12, x2
	ldr q24, [x12, #0]
	add v0.16b, v0.16b, v24.16b
	ldr q25, [x12, #16]
	add v1.16b, v1.16b, v25.16b
	ldr q26, [x12, #32]
	add v2.16b, v2.16b, v26.16b
	ldr q27, [x12, #48]
	add v3.16b, v3.16b, v27.16b
	ldr q28, [x12, #64]
	add v4.16b, v4.16b, v28.16b
	ldr q29, [x12, #80]
	add v5.16b, v5.16b, v29.16b
	ldr q30, [x12, #96]
	add v6.16b, v6.16b, v30.16b
	ldr q31, [x12, #112]
	add v7.16b, v7.16b, v31.16b
	ldr q24, [x12, #128]
	add v16.16b, v16.16b, v24.16b
	ldr q25, [x12, #144]
	add v17.16b, v17.16b, v25.16b
	ldr q26, [x12, #160]
	add v18.16b, v18.16b, v26.16b
	ldr q27, [x12, #176]
	add v19.16b, v19.16b, v27.16b
	ldr q28, [x12, #192]
	add v20.16b, v20.16b, v28.16b
	ldr q29, [x12, #208]
	add v21.16b, v21.16b, v29.16b
	ldr q30, [x12, #224]
	add v22.16b, v22.16b, v30.16b
	ldr q31, [x12, #240]
	add v23.16b, v23.16b, v31.16b
	sub x11, x11, #1
	cbnz x11, 3b
	str q0, [x0], #16
	str q1, [x0], #16
	str q2, [x0], #16
	str q3, [x0], #16
	str q4, [x0], #16
	str q5, [x0], #16
	str q6, [x0], #16
	str q7, [x0], #16
	str q16, [x0], #16
	str q17, [x0], #16
	str q18, [x0], #16
	str q19, [x0], #16
	str q20, [x0], #16
	str q21, [x0], #16
	str q22, [x0], #16
	str q23, [x0], #16
	sub x1, x1, x3, lsl #2
	add x2, x2, #256
	sub x9, x9, #1
	cbnz x9, 1b
	ret
.text
.p2align 6
.global o16ldr1
o16ldr1:
	mov x9, #1
1:
	mov x11, x3
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
3:
	ldr w12, [x1], #4
	add x12, x12, x2
	ldr q24, [x12, #0]
	add v0.16b, v0.16b, v24.16b
	ldr q24, [x12, #16]
	add v1.16b, v1.16b, v24.16b
	ldr q24, [x12, #32]
	add v2.16b, v2.16b, v24.16b
	ldr q24, [x12, #48]
	add v3.16b, v3.16b, v24.16b
	ldr q24, [x12, #64]
	add v4.16b, v4.16b, v24.16b
	ldr q24, [x12, #80]
	add v5.16b, v5.16b, v24.16b
	ldr q24, [x12, #96]
	add v6.16b, v6.16b, v24.16b
	ldr q24, [x12, #112]
	add v7.16b, v7.16b, v24.16b
	ldr q24, [x12, #128]
	add v16.16b, v16.16b, v24.16b
	ldr q24, [x12, #144]
	add v17.16b, v17.16b, v24.16b
	ldr q24, [x12, #160]
	add v18.16b, v18.16b, v24.16b
	ldr q24, [x12, #176]
	add v19.16b, v19.16b, v24.16b
	ldr q24, [x12, #192]
	add v20.16b, v20.16b, v24.16b
	ldr q24, [x12, #208]
	add v21.16b, v21.16b, v24.16b
	ldr q24, [x12, #224]
	add v22.16b, v22.16b, v24.16b
	ldr q24, [x12, #240]
	add v23.16b, v23.16b, v24.16b
	sub x11, x11, #1
	cbnz x11, 3b
	str q0, [x0], #16
	str q1, [x0], #16
	str q2, [x0], #16
	str q3, [x0], #16
	str q4, [x0], #16
	str q5, [x0], #16
	str q6, [x0], #16
	str q7, [x0], #16
	str q16, [x0], #16
	str q17, [x0], #16
	str q18, [x0], #16
	str q19, [x0], #16
	str q20, [x0], #16
	str q21, [x0], #16
	str q22, [x0], #16
	str q23, [x0], #16
	sub x1, x1, x3, lsl #2
	add x2, x2, #256
	sub x9, x9, #1
	cbnz x9, 1b
	ret

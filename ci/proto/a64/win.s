.text
.global mulwin
mulwin:
	dup v28.4s, w5
	mov x9, #4
1:
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	mov x10, x3
2:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	mov x11, x4
	cmp x10, x4
	csel x11, x10, x4, lo
	sub x10, x10, x11
3:
	ldr w12, [x1], #4
	add x12, x12, x2
	ldp q4, q5, [x12]
	ldp q6, q7, [x12, #32]
	add v0.8h, v0.8h, v4.8h
	add v1.8h, v1.8h, v5.8h
	add v2.8h, v2.8h, v6.8h
	add v3.8h, v3.8h, v7.8h
	sub x11, x11, #1
	cbnz x11, 3b
	add v16.8h, v16.8h, v0.8h
	ushr v0.8h, v0.8h, #8
	add v20.8h, v20.8h, v0.8h
	add v17.8h, v17.8h, v1.8h
	ushr v1.8h, v1.8h, #8
	add v21.8h, v21.8h, v1.8h
	add v18.8h, v18.8h, v2.8h
	ushr v2.8h, v2.8h, #8
	add v22.8h, v22.8h, v2.8h
	add v19.8h, v19.8h, v3.8h
	ushr v3.8h, v3.8h, #8
	add v23.8h, v23.8h, v3.8h
	cbnz x10, 2b
	movi v29.2d, #0
	shl v0.8h, v20.8h, #8
	sub v0.8h, v16.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v29.8h
	zip2 v4.8h, v1.8h, v29.8h
	zip1 v5.8h, v2.8h, v29.8h
	zip2 v6.8h, v2.8h, v29.8h
	sub v3.4s, v3.4s, v28.4s
	sub v4.4s, v4.4s, v28.4s
	sub v5.4s, v5.4s, v28.4s
	sub v6.4s, v6.4s, v28.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v17.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v29.8h
	zip2 v4.8h, v1.8h, v29.8h
	zip1 v5.8h, v2.8h, v29.8h
	zip2 v6.8h, v2.8h, v29.8h
	sub v3.4s, v3.4s, v28.4s
	sub v4.4s, v4.4s, v28.4s
	sub v5.4s, v5.4s, v28.4s
	sub v6.4s, v6.4s, v28.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v18.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v29.8h
	zip2 v4.8h, v1.8h, v29.8h
	zip1 v5.8h, v2.8h, v29.8h
	zip2 v6.8h, v2.8h, v29.8h
	sub v3.4s, v3.4s, v28.4s
	sub v4.4s, v4.4s, v28.4s
	sub v5.4s, v5.4s, v28.4s
	sub v6.4s, v6.4s, v28.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v19.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v29.8h
	zip2 v4.8h, v1.8h, v29.8h
	zip1 v5.8h, v2.8h, v29.8h
	zip2 v6.8h, v2.8h, v29.8h
	sub v3.4s, v3.4s, v28.4s
	sub v4.4s, v4.4s, v28.4s
	sub v5.4s, v5.4s, v28.4s
	sub v6.4s, v6.4s, v28.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	sub x1, x1, x3, lsl #2
	add x2, x2, #64
	add x0, x0, #256
	sub x9, x9, #1
	cbnz x9, 1b
	ret

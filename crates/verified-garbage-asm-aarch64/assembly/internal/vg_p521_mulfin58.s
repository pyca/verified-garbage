// The functions of `src/internal/vg_p521_mulfin58.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mulfin58:
	ldp x2, x3, [x22, #0]
	ldp q5, q6, [x25, #0]
	ldp x5, x6, [x22, #16]
	ldp x8, x9, [x22, #32]
	ldr q7, [x25, #32]
	ldp x1, x4, [x22, #48]
	ldr x7, [x22, #64]
	usra v6.2d, v5.2d, #6
	ldp x13, x14, [x23, #144]
	ldp x10, x11, [x23, #160]
	ldr x12, [x23, #184]
	ushl v16.2d, v7.2d, v28.2d
	mul x15, x12, x7
	umulh x16, x12, x7
	ldp q17, q18, [x25, #48]
	mul x17, x13, x7
	umulh x19, x13, x7
	ldr q19, [x25, #80]
	mul x20, x14, x7
	umulh x21, x14, x7
	mul x22, x11, x8
	usra v18.2d, v17.2d, #6
	umulh x27, x11, x8
	adds x15, x15, x22
	ushl v20.2d, v19.2d, v28.2d
	adc x16, x16, x27
	mul x22, x12, x8
	ldp q21, q22, [x25, #96]
	umulh x27, x12, x8
	adds x17, x17, x22
	adc x19, x19, x27
	ldr q23, [x25, #128]
	mul x22, x13, x8
	umulh x27, x13, x8
	usra v22.2d, v21.2d, #6
	adds x20, x20, x22
	adc x21, x21, x27
	ushl v24.2d, v23.2d, v28.2d
	mul x22, x10, x9
	umulh x27, x10, x9
	adds x15, x15, x22
	ldp q25, q5, [x25, #144]
	adc x16, x16, x27
	mul x22, x11, x9
	ldr q7, [x25, #176]
	umulh x27, x11, x9
	adds x17, x17, x22
	usra v5.2d, v25.2d, #6
	adc x19, x19, x27
	mul x22, x12, x9
	umulh x27, x12, x9
	ushl v17.2d, v7.2d, v28.2d
	adds x20, x20, x22
	adc x21, x21, x27
	ldp q19, q21, [x25, #192]
	stp x17, x20, [x24, #144]
	stp x16, x19, [x24, #160]
	stp x15, x21, [x24, #176]
	ldr q23, [x25, #224]
	ldp x13, x14, [x23, #128]
	ldp x10, x11, [x23, #144]
	usra v21.2d, v19.2d, #6
	ldr x12, [x23, #176]
	mul x15, x12, x4
	ushl v25.2d, v23.2d, v28.2d
	umulh x16, x12, x4
	mul x17, x13, x4
	umulh x19, x13, x4
	ldp q7, q19, [x25, #240]
	mul x20, x14, x4
	umulh x21, x14, x4
	ldr q23, [x25, #272]
	mul x22, x11, x5
	umulh x27, x11, x5
	usra v19.2d, v7.2d, #6
	adds x15, x15, x22
	adc x16, x16, x27
	mul x22, x12, x5
	ushl v7.2d, v23.2d, v28.2d
	umulh x27, x12, x5
	adds x17, x17, x22
	sub v23.2d, v6.2d, v18.2d
	adc x19, x19, x27
	mul x22, x13, x5
	add v23.2d, v23.2d, v5.2d
	umulh x27, x13, x5
	adds x20, x20, x22
	adc x21, x21, x27
	sub v5.2d, v16.2d, v20.2d
	mul x22, x10, x6
	umulh x27, x10, x6
	add v5.2d, v5.2d, v17.2d
	adds x15, x15, x22
	adc x16, x16, x27
	sub v17.2d, v22.2d, v6.2d
	mul x22, x11, x6
	umulh x27, x11, x6
	adds x17, x17, x22
	add v6.2d, v17.2d, v21.2d
	adc x19, x19, x27
	mul x22, x12, x6
	sub v17.2d, v24.2d, v16.2d
	umulh x27, x12, x6
	adds x20, x20, x22
	add v21.2d, v17.2d, v25.2d
	adc x21, x21, x27
	stp x17, x20, [x24, #192]
	stp x16, x19, [x24, #208]
	sub v16.2d, v18.2d, v22.2d
	stp x15, x21, [x24, #224]
	ldp x13, x14, [x23, #112]
	add v17.2d, v16.2d, v19.2d
	ldp x10, x11, [x23, #128]
	ldr x12, [x23, #200]
	mul x15, x12, x1
	sub v25.2d, v20.2d, v24.2d
	umulh x16, x12, x1
	mul x17, x13, x1
	add v18.2d, v25.2d, v7.2d
	umulh x19, x13, x1
	mul x20, x14, x1
	zip1 v22.2d, v5.2d, v21.2d
	umulh x21, x14, x1
	mul x22, x11, x2
	umulh x27, x11, x2
	zip2 v16.2d, v18.2d, v5.2d
	adds x15, x15, x22
	adc x16, x16, x27
	ushl v19.2d, v16.2d, v27.2d
	mul x22, x12, x2
	umulh x27, x12, x2
	add v20.2d, v22.2d, v19.2d
	adds x17, x17, x22
	adc x19, x19, x27
	mul x22, x13, x2
	ext v24.16b, v21.16b, v21.16b, #8
	umulh x27, x13, x2
	adds x20, x20, x22
	add v25.2d, v18.2d, v24.2d
	adc x21, x21, x27
	mul x22, x10, x3
	ushl v7.2d, v23.2d, v26.2d
	umulh x27, x10, x3
	adds x15, x15, x22
	adc x16, x16, x27
	add v5.2d, v7.2d, v0.2d
	mul x22, x11, x3
	umulh x27, x11, x3
	ushl v16.2d, v6.2d, v26.2d
	adds x17, x17, x22
	adc x19, x19, x27
	add v22.2d, v16.2d, v1.2d
	mul x22, x12, x3
	umulh x27, x12, x3
	adds x20, x20, x22
	ushl v19.2d, v17.2d, v26.2d
	adc x21, x21, x27
	stp x17, x20, [x24, #240]
	add v21.2d, v19.2d, v2.2d
	stp x16, x19, [x24, #256]
	stp x15, x21, [x24, #272]
	ushl v18.2d, v20.2d, v26.2d
	sub x22, x1, x4
	sub x1, x7, x1
	sub x4, x4, x7
	add v24.2d, v18.2d, v3.2d
	add x7, x22, #0
	sub x22, x2, x5
	ushl v23.2d, v25.2d, v26.2d
	sub x2, x8, x2
	sub x5, x5, x8
	add x8, x22, #0
	add v7.2d, v23.2d, v4.2d
	sub x22, x3, x6
	sub x3, x9, x3
	zip1 v6.2d, v24.2d, v5.2d
	sub x6, x6, x9
	add x9, x22, #0
	ext v16.16b, v24.16b, v22.16b, #8
	ldp x10, x11, [x23, #80]
	ldp x13, x14, [x23, #96]
	ldr x12, [x23, #192]
	zip1 v17.2d, v7.2d, v21.2d
	mul x15, x12, x4
	smulh x16, x12, x4
	zip2 v19.2d, v21.2d, v5.2d
	mul x17, x13, x4
	smulh x19, x13, x4
	ext v20.16b, v22.16b, v22.16b, #8
	mul x20, x14, x4
	smulh x21, x14, x4
	mul x22, x11, x5
	ushl v18.2d, v19.2d, v29.2d
	smulh x27, x11, x5
	adds x15, x15, x22
	and v25.16b, v5.16b, v30.16b
	adc x16, x16, x27
	mul x22, x12, x5
	usra v25.2d, v6.2d, #58
	smulh x27, x12, x5
	adds x17, x17, x22
	adc x19, x19, x27
	and v23.16b, v22.16b, v30.16b
	mul x22, x13, x5
	smulh x27, x13, x5
	usra v23.2d, v16.2d, #58
	adds x20, x20, x22
	adc x21, x21, x27
	and v19.16b, v21.16b, v31.16b
	mul x22, x10, x6
	smulh x27, x10, x6
	adds x15, x15, x22
	usra v19.2d, v17.2d, #58
	adc x16, x16, x27
	mul x22, x11, x6
	and v5.16b, v24.16b, v30.16b
	smulh x27, x11, x6
	adds x17, x17, x22
	add v6.2d, v5.2d, v18.2d
	adc x19, x19, x27
	mul x22, x12, x6
	smulh x27, x12, x6
	and v22.16b, v7.16b, v30.16b
	adds x20, x20, x22
	adc x21, x21, x27
	usra v22.2d, v20.2d, #58
	stp x17, x20, [x24, #0]
	stp x16, x19, [x24, #16]
	stp x15, x21, [x24, #32]
	shl v16.2d, v25.2d, #3
	ldp x13, x14, [x23, #0]
	ldr x12, [x23, #48]
	shl v21.2d, v23.2d, #3
	ldp x10, x11, [x23, #96]
	mul x15, x12, x1
	shl v17.2d, v19.2d, #3
	smulh x16, x12, x1
	mul x17, x13, x1
	smulh x19, x13, x1
	shl v24.2d, v6.2d, #3
	mul x20, x14, x1
	smulh x21, x14, x1
	shl v5.2d, v22.2d, #3
	mul x22, x11, x2
	smulh x27, x11, x2
	stp q16, q21, [x26, #0]
	adds x15, x15, x22
	adc x16, x16, x27
	mul x22, x12, x2
	stp q17, q24, [x26, #32]
	smulh x27, x12, x2
	adds x17, x17, x22
	str q5, [x26, #64]
	adc x19, x19, x27
	mul x22, x13, x2
	add v18.2d, v21.2d, v21.2d
	smulh x27, x13, x2
	adds x20, x20, x22
	adc x21, x21, x27
	str q18, [x26, #80]
	mul x22, x10, x3
	smulh x27, x10, x3
	add v7.2d, v17.2d, v17.2d
	adds x15, x15, x22
	adc x16, x16, x27
	str q7, [x26, #96]
	mul x22, x11, x3
	smulh x27, x11, x3
	adds x17, x17, x22
	add v20.2d, v16.2d, v21.2d
	adc x19, x19, x27
	mul x22, x12, x3
	add v25.2d, v20.2d, v17.2d
	smulh x27, x12, x3
	adds x20, x20, x22
	str q25, [x26, #112]
	adc x21, x21, x27
	stp x17, x20, [x24, #48]
	stp x16, x19, [x24, #64]
	add v23.2d, v25.2d, v17.2d
	stp x15, x21, [x24, #80]
	ldp x10, x11, [x23, #0]
	str q23, [x26, #128]
	ldp x13, x14, [x23, #16]
	ldr x12, [x23, #56]
	mul x15, x12, x7
	add v19.2d, v23.2d, v21.2d
	smulh x16, x12, x7
	mul x17, x13, x7
	str q19, [x26, #144]
	smulh x19, x13, x7
	mul x20, x14, x7
	add v6.2d, v19.2d, v16.2d
	smulh x21, x14, x7
	mul x22, x11, x8
	smulh x27, x11, x8
	str q6, [x26, #160]
	adds x15, x15, x22
	adc x16, x16, x27
	ext v22.16b, v24.16b, v24.16b, #8
	mul x22, x12, x8
	smulh x27, x12, x8
	add v18.2d, v24.2d, v22.2d
	adds x17, x17, x22
	adc x19, x19, x27
	mul x22, x13, x8
	add v7.2d, v18.2d, v5.2d
	smulh x27, x13, x8
	adds x20, x20, x22
	add v20.2d, v7.2d, v5.2d
	adc x21, x21, x27
	mul x22, x10, x9
	add v25.2d, v20.2d, v22.2d
	smulh x27, x10, x9
	adds x15, x15, x22
	adc x16, x16, x27
	zip1 v17.2d, v20.2d, v25.2d
	mul x22, x11, x9
	smulh x27, x11, x9
	str q17, [x26, #176]
	adds x17, x17, x22
	adc x19, x19, x27
	add v23.2d, v5.2d, v5.2d
	mul x22, x12, x9
	smulh x27, x12, x9
	adds x20, x20, x22
	zip1 v21.2d, v23.2d, v7.2d
	adc x21, x21, x27
	stp x17, x20, [x24, #96]
	str q21, [x26, #192]
	stp x16, x19, [x24, #112]
	stp x15, x21, [x24, #128]
	ret
	.p2align 6

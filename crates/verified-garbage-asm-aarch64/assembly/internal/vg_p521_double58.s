// The functions of `src/internal/vg_p521_double58.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_double58:
	ldp x2, x3, [x0, #0]
	ldp q0, q1, [x26, #32]
	ldp x5, x6, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x1, x4, [x0, #48]
	ldr x7, [x0, #64]
	ldp x13, x14, [x0, #224]
	ldp x10, x11, [x0, #240]
	usra v1.2d, v0.2d, #6
	ldr x12, [x0, #264]
	mul x15, x12, x7
	umulh x16, x12, x7
	mul x17, x13, x7
	umulh x19, x13, x7
	mul x20, x14, x7
	umulh x21, x14, x7
	ldp q2, q3, [x26, #64]
	mul x22, x11, x8
	umulh x23, x11, x8
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x12, x8
	umulh x23, x12, x8
	usra v3.2d, v2.2d, #6
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x13, x8
	umulh x23, x13, x8
	adds x20, x20, x22
	adc x21, x21, x23
	mul x22, x10, x9
	ldp q4, q5, [x26, #96]
	umulh x23, x10, x9
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x11, x9
	umulh x23, x11, x9
	adds x17, x17, x22
	adc x19, x19, x23
	usra v5.2d, v4.2d, #6
	mul x22, x12, x9
	umulh x23, x12, x9
	adds x20, x20, x22
	adc x21, x21, x23
	stp x17, x20, [x24, #128]
	stp x16, x19, [x24, #144]
	ldp q6, q7, [x26, #128]
	stp x15, x21, [x24, #160]
	ldp x13, x14, [x0, #208]
	ldp x10, x11, [x0, #224]
	ldr x12, [x0, #256]
	mul x15, x12, x4
	umulh x16, x12, x4
	mul x17, x13, x4
	ushl v16.2d, v7.2d, v27.2d
	umulh x19, x13, x4
	mul x20, x14, x4
	umulh x21, x14, x4
	mul x22, x11, x5
	umulh x23, x11, x5
	adds x15, x15, x22
	adc x16, x16, x23
	usra v16.2d, v6.2d, #6
	mul x22, x12, x5
	umulh x23, x12, x5
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x13, x5
	umulh x23, x13, x5
	ldp q17, q18, [x26, #160]
	adds x20, x20, x22
	adc x21, x21, x23
	mul x22, x10, x6
	umulh x23, x10, x6
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x11, x6
	usra v18.2d, v17.2d, #6
	umulh x23, x11, x6
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x12, x6
	umulh x23, x12, x6
	adds x20, x20, x22
	adc x21, x21, x23
	zip1 v19.2d, v16.2d, v1.2d
	stp x17, x20, [x24, #176]
	stp x16, x19, [x24, #192]
	stp x15, x21, [x24, #208]
	ldp x13, x14, [x0, #192]
	ldp x10, x11, [x0, #208]
	ldr x12, [x0, #280]
	ext v20.16b, v16.16b, v3.16b, #8
	mul x15, x12, x1
	umulh x16, x12, x1
	mul x17, x13, x1
	umulh x19, x13, x1
	mul x20, x14, x1
	umulh x21, x14, x1
	mul x22, x11, x2
	zip1 v21.2d, v18.2d, v5.2d
	umulh x23, x11, x2
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x12, x2
	umulh x23, x12, x2
	adds x17, x17, x22
	adc x19, x19, x23
	zip2 v22.2d, v5.2d, v1.2d
	mul x22, x13, x2
	umulh x23, x13, x2
	adds x20, x20, x22
	adc x21, x21, x23
	mul x22, x10, x3
	umulh x23, x10, x3
	ext v23.16b, v3.16b, v3.16b, #8
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x11, x3
	umulh x23, x11, x3
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x12, x3
	ushl v24.2d, v22.2d, v29.2d
	umulh x23, x12, x3
	adds x20, x20, x22
	adc x21, x21, x23
	stp x17, x20, [x24, #224]
	stp x16, x19, [x24, #240]
	stp x15, x21, [x24, #256]
	sub x22, x1, x4
	and v25.16b, v1.16b, v30.16b
	sub x1, x7, x1
	sub x4, x4, x7
	add x7, x22, #0
	sub x22, x2, x5
	sub x2, x8, x2
	sub x5, x5, x8
	usra v25.2d, v19.2d, #58
	add x8, x22, #0
	sub x22, x3, x6
	sub x3, x9, x3
	sub x6, x6, x9
	add x9, x22, #0
	ldp x10, x11, [x0, #160]
	ldp x13, x14, [x0, #176]
	and v26.16b, v3.16b, v30.16b
	ldr x12, [x0, #272]
	mul x15, x12, x4
	smulh x16, x12, x4
	mul x17, x13, x4
	smulh x19, x13, x4
	mul x20, x14, x4
	smulh x21, x14, x4
	usra v26.2d, v20.2d, #58
	mul x22, x11, x5
	smulh x23, x11, x5
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x12, x5
	smulh x23, x12, x5
	and v0.16b, v5.16b, v31.16b
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x13, x5
	smulh x23, x13, x5
	adds x20, x20, x22
	adc x21, x21, x23
	mul x22, x10, x6
	usra v0.2d, v21.2d, #58
	smulh x23, x10, x6
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x11, x6
	smulh x23, x11, x6
	adds x17, x17, x22
	adc x19, x19, x23
	and v2.16b, v16.16b, v30.16b
	mul x22, x12, x6
	smulh x23, x12, x6
	adds x20, x20, x22
	adc x21, x21, x23
	stp x17, x20, [x0, #496]
	stp x16, x19, [x24, #0]
	add v4.2d, v2.2d, v24.2d
	stp x15, x21, [x24, #16]
	ldp x13, x14, [x0, #80]
	ldr x12, [x0, #128]
	ldp x10, x11, [x0, #176]
	mul x15, x12, x1
	smulh x16, x12, x1
	mul x17, x13, x1
	and v7.16b, v18.16b, v30.16b
	smulh x19, x13, x1
	mul x20, x14, x1
	smulh x21, x14, x1
	mul x22, x11, x2
	smulh x23, x11, x2
	adds x15, x15, x22
	adc x16, x16, x23
	usra v7.2d, v23.2d, #58
	mul x22, x12, x2
	smulh x23, x12, x2
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x13, x2
	smulh x23, x13, x2
	shl v6.2d, v25.2d, #3
	adds x20, x20, x22
	adc x21, x21, x23
	mul x22, x10, x3
	smulh x23, x10, x3
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x11, x3
	shl v17.2d, v26.2d, #3
	smulh x23, x11, x3
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x12, x3
	smulh x23, x12, x3
	adds x20, x20, x22
	adc x21, x21, x23
	shl v22.2d, v0.2d, #3
	stp x17, x20, [x24, #32]
	stp x16, x19, [x24, #48]
	stp x15, x21, [x24, #64]
	ldp x10, x11, [x0, #80]
	ldp x13, x14, [x0, #96]
	ldr x12, [x0, #136]
	shl v1.2d, v4.2d, #3
	mul x15, x12, x7
	smulh x16, x12, x7
	mul x17, x13, x7
	smulh x19, x13, x7
	mul x20, x14, x7
	smulh x21, x14, x7
	mul x22, x11, x8
	shl v19.2d, v7.2d, #3
	smulh x23, x11, x8
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x12, x8
	smulh x23, x12, x8
	adds x17, x17, x22
	adc x19, x19, x23
	stp q6, q17, [x0, #288]
	mul x22, x13, x8
	smulh x23, x13, x8
	adds x20, x20, x22
	adc x21, x21, x23
	mul x22, x10, x9
	smulh x23, x10, x9
	stp q22, q1, [x0, #320]
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x11, x9
	smulh x23, x11, x9
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x12, x9
	str q19, [x0, #352]
	smulh x23, x12, x9
	adds x20, x20, x22
	adc x21, x21, x23
	stp x17, x20, [x24, #80]
	stp x16, x19, [x24, #96]
	stp x15, x21, [x24, #112]
	ldp x2, x3, [x0, #288]
	ldr q0, [x0, #496]
	ldp x5, x6, [x0, #304]
	ldp q1, q2, [x24, #0]
	ldp x8, x9, [x0, #320]
	ldp x1, x4, [x0, #336]
	usra v1.2d, v0.2d, #6
	ldr x7, [x0, #352]
	ldp x13, x14, [x25, #272]
	ushl v3.2d, v2.2d, v28.2d
	ldp x10, x11, [x25, #288]
	ldr x12, [x25, #312]
	ldp q4, q5, [x24, #32]
	mul x15, x12, x7
	umulh x16, x12, x7
	ldr q6, [x24, #64]
	mul x17, x13, x7
	umulh x19, x13, x7
	usra v5.2d, v4.2d, #6
	mul x20, x14, x7
	umulh x21, x14, x7
	ushl v7.2d, v6.2d, v28.2d
	mul x22, x11, x8
	umulh x23, x11, x8
	ldp q16, q17, [x24, #80]
	adds x15, x15, x22
	adc x16, x16, x23
	ldr q18, [x24, #112]
	mul x22, x12, x8
	umulh x23, x12, x8
	usra v17.2d, v16.2d, #6
	adds x17, x17, x22
	adc x19, x19, x23
	ushl v19.2d, v18.2d, v28.2d
	mul x22, x13, x8
	ldp q20, q21, [x24, #128]
	umulh x23, x13, x8
	adds x20, x20, x22
	ldr q22, [x24, #160]
	adc x21, x21, x23
	mul x22, x10, x9
	usra v21.2d, v20.2d, #6
	umulh x23, x10, x9
	adds x15, x15, x22
	ushl v23.2d, v22.2d, v28.2d
	adc x16, x16, x23
	mul x22, x11, x9
	ldp q24, q25, [x24, #176]
	umulh x23, x11, x9
	adds x17, x17, x22
	ldr q26, [x24, #208]
	adc x19, x19, x23
	mul x22, x12, x9
	usra v25.2d, v24.2d, #6
	umulh x23, x12, x9
	adds x20, x20, x22
	ushl v0.2d, v26.2d, v28.2d
	adc x21, x21, x23
	stp x17, x20, [x24, #416]
	ldp q2, q4, [x24, #224]
	stp x16, x19, [x24, #432]
	stp x15, x21, [x24, #448]
	ldr q6, [x24, #256]
	ldp x13, x14, [x25, #256]
	ldp x10, x11, [x25, #272]
	usra v4.2d, v2.2d, #6
	ldr x12, [x25, #304]
	ushl v16.2d, v6.2d, v28.2d
	mul x15, x12, x4
	umulh x16, x12, x4
	sub v18.2d, v1.2d, v5.2d
	mul x17, x13, x4
	umulh x19, x13, x4
	add v20.2d, v18.2d, v21.2d
	mul x20, x14, x4
	umulh x21, x14, x4
	sub v22.2d, v3.2d, v7.2d
	mul x22, x11, x5
	umulh x23, x11, x5
	add v24.2d, v22.2d, v23.2d
	adds x15, x15, x22
	adc x16, x16, x23
	sub v26.2d, v17.2d, v1.2d
	mul x22, x12, x5
	umulh x23, x12, x5
	add v2.2d, v26.2d, v25.2d
	adds x17, x17, x22
	adc x19, x19, x23
	sub v6.2d, v19.2d, v3.2d
	mul x22, x13, x5
	umulh x23, x13, x5
	add v18.2d, v6.2d, v0.2d
	adds x20, x20, x22
	adc x21, x21, x23
	sub v21.2d, v5.2d, v17.2d
	mul x22, x10, x6
	umulh x23, x10, x6
	add v22.2d, v21.2d, v4.2d
	adds x15, x15, x22
	sub v23.2d, v7.2d, v19.2d
	adc x16, x16, x23
	mul x22, x11, x6
	add v1.2d, v23.2d, v16.2d
	umulh x23, x11, x6
	adds x17, x17, x22
	zip1 v26.2d, v24.2d, v18.2d
	adc x19, x19, x23
	mul x22, x12, x6
	zip2 v25.2d, v1.2d, v24.2d
	umulh x23, x12, x6
	adds x20, x20, x22
	ushl v3.2d, v25.2d, v27.2d
	adc x21, x21, x23
	stp x17, x20, [x24, #464]
	add v6.2d, v26.2d, v3.2d
	stp x16, x19, [x24, #480]
	stp x15, x21, [x24, #496]
	ext v0.16b, v18.16b, v18.16b, #8
	ldp x13, x14, [x25, #240]
	ldp x10, x11, [x25, #256]
	add v5.2d, v1.2d, v0.2d
	ldr x12, [x25, #328]
	mul x15, x12, x1
	ldp q17, q21, [x26, #192]
	umulh x16, x12, x1
	mul x17, x13, x1
	ldp q4, q7, [x26, #224]
	umulh x19, x13, x1
	mul x20, x14, x1
	ldr q19, [x26, #256]
	umulh x21, x14, x1
	ldr q23, [x0, #288]
	mul x22, x11, x2
	umulh x23, x11, x2
	ushr v16.2d, v23.2d, #3
	adds x15, x15, x22
	adc x16, x16, x23
	ldr q24, [x0, #304]
	mul x22, x12, x2
	umulh x23, x12, x2
	ushr v25.2d, v24.2d, #3
	adds x17, x17, x22
	adc x19, x19, x23
	ldr q26, [x0, #320]
	mul x22, x13, x2
	umulh x23, x13, x2
	ushr v3.2d, v26.2d, #3
	adds x20, x20, x22
	adc x21, x21, x23
	ldr q18, [x0, #336]
	mul x22, x10, x3
	umulh x23, x10, x3
	ushr v1.2d, v18.2d, #3
	adds x15, x15, x22
	adc x16, x16, x23
	ldr q0, [x0, #352]
	mul x22, x11, x3
	umulh x23, x11, x3
	ushr v23.2d, v0.2d, #3
	adds x17, x17, x22
	adc x19, x19, x23
	ldr q24, [x26, #432]
	mul x22, x12, x3
	add v26.2d, v24.2d, v20.2d
	umulh x23, x12, x3
	adds x20, x20, x22
	sub v18.2d, v26.2d, v17.2d
	adc x21, x21, x23
	stp x17, x20, [x25, #0]
	add v0.2d, v18.2d, v16.2d
	stp x16, x19, [x25, #16]
	stp x15, x21, [x25, #32]
	ldr q24, [x26, #448]
	sub x22, x1, x4
	sub x1, x7, x1
	add v20.2d, v24.2d, v2.2d
	sub x4, x4, x7
	add x7, x22, #0
	sub v26.2d, v20.2d, v21.2d
	sub x22, x2, x5
	sub x2, x8, x2
	add v17.2d, v26.2d, v25.2d
	sub x5, x5, x8
	add x8, x22, #0
	ldr q18, [x26, #464]
	sub x22, x3, x6
	sub x3, x9, x3
	add v16.2d, v18.2d, v22.2d
	sub x6, x6, x9
	add x9, x22, #0
	sub v24.2d, v16.2d, v4.2d
	ldp x10, x11, [x25, #208]
	ldp x13, x14, [x25, #224]
	add v2.2d, v24.2d, v3.2d
	ldr x12, [x25, #320]
	ldr q20, [x26, #480]
	mul x15, x12, x4
	smulh x16, x12, x4
	add v21.2d, v20.2d, v6.2d
	mul x17, x13, x4
	smulh x19, x13, x4
	sub v26.2d, v21.2d, v7.2d
	mul x20, x14, x4
	smulh x21, x14, x4
	add v25.2d, v26.2d, v1.2d
	mul x22, x11, x5
	smulh x23, x11, x5
	ldr q18, [x26, #496]
	adds x15, x15, x22
	adc x16, x16, x23
	add v22.2d, v18.2d, v5.2d
	mul x22, x12, x5
	smulh x23, x12, x5
	sub v16.2d, v22.2d, v19.2d
	adds x17, x17, x22
	adc x19, x19, x23
	add v4.2d, v16.2d, v23.2d
	mul x22, x13, x5
	smulh x23, x13, x5
	zip1 v24.2d, v25.2d, v0.2d
	adds x20, x20, x22
	adc x21, x21, x23
	ext v3.16b, v25.16b, v17.16b, #8
	mul x22, x10, x6
	smulh x23, x10, x6
	zip1 v20.2d, v4.2d, v2.2d
	adds x15, x15, x22
	zip2 v6.2d, v2.2d, v0.2d
	adc x16, x16, x23
	mul x22, x11, x6
	ext v21.16b, v17.16b, v17.16b, #8
	smulh x23, x11, x6
	adds x17, x17, x22
	ushl v7.2d, v6.2d, v29.2d
	adc x19, x19, x23
	mul x22, x12, x6
	and v26.16b, v0.16b, v30.16b
	smulh x23, x12, x6
	adds x20, x20, x22
	usra v26.2d, v24.2d, #58
	adc x21, x21, x23
	stp x17, x20, [x24, #272]
	and v1.16b, v17.16b, v30.16b
	stp x16, x19, [x24, #288]
	stp x15, x21, [x24, #304]
	usra v1.2d, v3.2d, #58
	ldp x13, x14, [x25, #128]
	ldr x12, [x25, #176]
	and v18.16b, v2.16b, v31.16b
	ldp x10, x11, [x25, #224]
	mul x15, x12, x1
	usra v18.2d, v20.2d, #58
	smulh x16, x12, x1
	mul x17, x13, x1
	and v5.16b, v25.16b, v30.16b
	smulh x19, x13, x1
	mul x20, x14, x1
	add v22.2d, v5.2d, v7.2d
	smulh x21, x14, x1
	and v19.16b, v4.16b, v30.16b
	mul x22, x11, x2
	smulh x23, x11, x2
	usra v19.2d, v21.2d, #58
	adds x15, x15, x22
	adc x16, x16, x23
	shl v16.2d, v26.2d, #3
	mul x22, x12, x2
	smulh x23, x12, x2
	shl v23.2d, v1.2d, #3
	adds x17, x17, x22
	adc x19, x19, x23
	shl v6.2d, v18.2d, #3
	mul x22, x13, x2
	smulh x23, x13, x2
	shl v0.2d, v22.2d, #3
	adds x20, x20, x22
	adc x21, x21, x23
	shl v24.2d, v19.2d, #3
	mul x22, x10, x3
	smulh x23, x10, x3
	stp q16, q23, [x0, #80]
	adds x15, x15, x22
	adc x16, x16, x23
	stp q6, q0, [x0, #112]
	mul x22, x11, x3
	smulh x23, x11, x3
	str q24, [x0, #144]
	adds x17, x17, x22
	adc x19, x19, x23
	add v17.2d, v23.2d, v23.2d
	mul x22, x12, x3
	str q17, [x0, #160]
	smulh x23, x12, x3
	adds x20, x20, x22
	add v3.2d, v6.2d, v6.2d
	adc x21, x21, x23
	stp x17, x20, [x24, #320]
	str q3, [x0, #176]
	stp x16, x19, [x24, #336]
	stp x15, x21, [x24, #352]
	add v2.2d, v16.2d, v23.2d
	ldp x10, x11, [x25, #128]
	ldp x13, x14, [x25, #144]
	add v20.2d, v2.2d, v6.2d
	ldr x12, [x25, #184]
	mul x15, x12, x7
	str q20, [x0, #192]
	smulh x16, x12, x7
	mul x17, x13, x7
	add v25.2d, v20.2d, v6.2d
	smulh x19, x13, x7
	mul x20, x14, x7
	str q25, [x0, #208]
	smulh x21, x14, x7
	mul x22, x11, x8
	add v5.2d, v25.2d, v23.2d
	smulh x23, x11, x8
	adds x15, x15, x22
	str q5, [x0, #224]
	adc x16, x16, x23
	mul x22, x12, x8
	add v7.2d, v5.2d, v16.2d
	smulh x23, x12, x8
	str q7, [x0, #240]
	adds x17, x17, x22
	adc x19, x19, x23
	ext v4.16b, v0.16b, v0.16b, #8
	mul x22, x13, x8
	smulh x23, x13, x8
	add v21.2d, v0.2d, v4.2d
	adds x20, x20, x22
	adc x21, x21, x23
	add v26.2d, v21.2d, v24.2d
	mul x22, x10, x9
	smulh x23, x10, x9
	add v1.2d, v26.2d, v24.2d
	adds x15, x15, x22
	adc x16, x16, x23
	add v18.2d, v1.2d, v4.2d
	mul x22, x11, x9
	smulh x23, x11, x9
	zip1 v22.2d, v1.2d, v18.2d
	adds x17, x17, x22
	adc x19, x19, x23
	str q22, [x0, #256]
	mul x22, x12, x9
	smulh x23, x12, x9
	add v19.2d, v24.2d, v24.2d
	adds x20, x20, x22
	adc x21, x21, x23
	zip1 v17.2d, v19.2d, v26.2d
	stp x17, x20, [x24, #368]
	stp x16, x19, [x24, #384]
	str q17, [x0, #272]
	stp x15, x21, [x24, #400]
	ldp x2, x3, [x0, #80]
	ldp q0, q1, [x24, #272]
	ldp x5, x6, [x0, #96]
	ldp x8, x9, [x0, #112]
	ldp x1, x4, [x0, #128]
	ldr x7, [x0, #144]
	ldr q2, [x24, #304]
	add x10, x2, x2
	add x11, x3, x3
	add x12, x4, x4
	add x13, x5, x5
	usra v1.2d, v0.2d, #6
	add x14, x6, x6
	add x15, x7, x7
	add x16, x8, x8
	add x17, x9, x9
	ushl v3.2d, v2.2d, v28.2d
	mul x19, x1, x1
	umulh x20, x1, x1
	mul x21, x10, x17
	umulh x22, x10, x17
	adds x19, x19, x21
	ldp q4, q5, [x24, #320]
	adc x20, x20, x22
	mul x21, x11, x16
	umulh x22, x11, x16
	adds x19, x19, x21
	ldr q6, [x24, #352]
	adc x20, x20, x22
	mul x21, x12, x15
	umulh x22, x12, x15
	adds x19, x19, x21
	usra v5.2d, v4.2d, #6
	adc x20, x20, x22
	mul x21, x13, x14
	umulh x22, x13, x14
	adds x19, x19, x21
	adc x20, x20, x22
	ushl v7.2d, v6.2d, v28.2d
	str x19, [x24, #80]
	str x20, [x24, #0]
	mul x19, x1, x10
	umulh x20, x1, x10
	ldp q16, q17, [x24, #368]
	mul x21, x11, x17
	umulh x22, x11, x17
	adds x19, x19, x21
	adc x20, x20, x22
	ldr q18, [x24, #400]
	mul x21, x12, x16
	umulh x22, x12, x16
	adds x19, x19, x21
	adc x20, x20, x22
	usra v17.2d, v16.2d, #6
	mul x21, x13, x15
	umulh x22, x13, x15
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x14, x6
	ushl v19.2d, v18.2d, v28.2d
	umulh x22, x14, x6
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x0, #496]
	ldp q20, q21, [x24, #416]
	str x20, [x24, #8]
	mul x19, x1, x11
	umulh x20, x1, x11
	mul x21, x2, x2
	ldr q22, [x24, #448]
	umulh x22, x2, x2
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x12, x17
	umulh x22, x12, x17
	usra v21.2d, v20.2d, #6
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x13, x16
	umulh x22, x13, x16
	ushl v23.2d, v22.2d, v28.2d
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x14, x15
	umulh x22, x14, x15
	ldp q24, q25, [x24, #464]
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x0, #504]
	str x20, [x24, #104]
	ldr q26, [x24, #496]
	mul x19, x1, x12
	umulh x20, x1, x12
	mul x21, x2, x11
	umulh x22, x2, x11
	adds x19, x19, x21
	usra v25.2d, v24.2d, #6
	adc x20, x20, x22
	mul x21, x13, x17
	umulh x22, x13, x17
	adds x19, x19, x21
	ushl v0.2d, v26.2d, v28.2d
	adc x20, x20, x22
	mul x21, x14, x16
	umulh x22, x14, x16
	adds x19, x19, x21
	ldp q2, q4, [x25, #0]
	adc x20, x20, x22
	mul x21, x15, x7
	umulh x22, x15, x7
	adds x19, x19, x21
	adc x20, x20, x22
	ldr q6, [x25, #32]
	str x19, [x24, #88]
	str x20, [x24, #32]
	mul x19, x1, x13
	umulh x20, x1, x13
	usra v4.2d, v2.2d, #6
	mul x21, x2, x12
	umulh x22, x2, x12
	adds x19, x19, x21
	adc x20, x20, x22
	ushl v16.2d, v6.2d, v28.2d
	mul x21, x3, x3
	umulh x22, x3, x3
	adds x19, x19, x21
	adc x20, x20, x22
	sub v18.2d, v1.2d, v5.2d
	mul x21, x14, x17
	umulh x22, x14, x17
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x15, x16
	add v20.2d, v18.2d, v21.2d
	umulh x22, x15, x16
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x24, #16]
	sub v22.2d, v3.2d, v7.2d
	str x20, [x24, #40]
	mul x19, x1, x14
	umulh x20, x1, x14
	mul x21, x2, x13
	add v24.2d, v22.2d, v23.2d
	umulh x22, x2, x13
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x3, x12
	umulh x22, x3, x12
	sub v26.2d, v17.2d, v1.2d
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x15, x17
	umulh x22, x15, x17
	add v2.2d, v26.2d, v25.2d
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x16, x8
	umulh x22, x16, x8
	sub v6.2d, v19.2d, v3.2d
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x24, #24]
	str x20, [x24, #128]
	add v18.2d, v6.2d, v0.2d
	mul x19, x1, x15
	umulh x20, x1, x15
	mul x21, x2, x14
	umulh x22, x2, x14
	adds x19, x19, x21
	sub v21.2d, v5.2d, v17.2d
	adc x20, x20, x22
	mul x21, x3, x13
	umulh x22, x3, x13
	adds x19, x19, x21
	add v22.2d, v21.2d, v4.2d
	adc x20, x20, x22
	mul x21, x4, x4
	umulh x22, x4, x4
	adds x19, x19, x21
	sub v23.2d, v7.2d, v19.2d
	adc x20, x20, x22
	mul x21, x16, x17
	umulh x22, x16, x17
	adds x19, x19, x21
	adc x20, x20, x22
	add v1.2d, v23.2d, v16.2d
	str x19, [x24, #112]
	str x20, [x24, #64]
	mul x19, x1, x16
	umulh x20, x1, x16
	zip1 v26.2d, v24.2d, v18.2d
	mul x21, x2, x15
	umulh x22, x2, x15
	adds x19, x19, x21
	adc x20, x20, x22
	zip2 v25.2d, v1.2d, v24.2d
	mul x21, x3, x14
	umulh x22, x3, x14
	adds x19, x19, x21
	adc x20, x20, x22
	ushl v3.2d, v25.2d, v27.2d
	mul x21, x4, x13
	umulh x22, x4, x13
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x17, x9
	add v6.2d, v26.2d, v3.2d
	umulh x22, x17, x9
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x24, #48]
	ext v0.16b, v18.16b, v18.16b, #8
	str x20, [x24, #72]
	mul x19, x1, x17
	umulh x20, x1, x17
	mul x21, x2, x16
	add v5.2d, v1.2d, v0.2d
	umulh x22, x2, x16
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x3, x15
	umulh x22, x3, x15
	stp q20, q2, [x26, #32]
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x4, x14
	umulh x22, x4, x14
	stp q22, q6, [x26, #64]
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x5, x5
	umulh x22, x5, x5
	str q5, [x26, #96]
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x24, #56]
	str x20, [x24, #96]
	ldp x2, x3, [x0, #288]
	ldr q0, [x0, #496]
	ldp x5, x6, [x0, #304]
	ldp x8, x9, [x0, #320]
	ldp x1, x4, [x0, #336]
	ldr q1, [x24, #0]
	ldr x7, [x0, #352]
	add x10, x2, x2
	add x11, x3, x3
	add x12, x4, x4
	usra v1.2d, v0.2d, #6
	add x13, x5, x5
	add x14, x6, x6
	add x15, x7, x7
	ldp q2, q3, [x24, #16]
	add x16, x8, x8
	add x17, x9, x9
	mul x19, x1, x1
	umulh x20, x1, x1
	usra v3.2d, v2.2d, #6
	mul x21, x10, x17
	umulh x22, x10, x17
	adds x19, x19, x21
	ldp q4, q5, [x24, #48]
	adc x20, x20, x22
	mul x21, x11, x16
	umulh x22, x11, x16
	adds x19, x19, x21
	usra v5.2d, v4.2d, #6
	adc x20, x20, x22
	mul x21, x12, x15
	umulh x22, x12, x15
	adds x19, x19, x21
	ldp q6, q7, [x24, #80]
	adc x20, x20, x22
	mul x21, x13, x14
	umulh x22, x13, x14
	ushl v16.2d, v7.2d, v27.2d
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x24, #368]
	str x20, [x24, #288]
	usra v16.2d, v6.2d, #6
	mul x19, x1, x10
	umulh x20, x1, x10
	mul x21, x11, x17
	ldp q17, q18, [x24, #112]
	umulh x22, x11, x17
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x12, x16
	usra v18.2d, v17.2d, #6
	umulh x22, x12, x16
	adds x19, x19, x21
	adc x20, x20, x22
	ldp q19, q20, [x26, #32]
	mul x21, x13, x15
	umulh x22, x13, x15
	adds x19, x19, x21
	adc x20, x20, x22
	ldp q21, q22, [x26, #64]
	mul x21, x14, x6
	umulh x22, x14, x6
	adds x19, x19, x21
	adc x20, x20, x22
	ldr q23, [x26, #96]
	str x19, [x24, #272]
	str x20, [x24, #296]
	mul x19, x1, x11
	ldr q24, [x26, #432]
	umulh x20, x1, x11
	mul x21, x2, x2
	umulh x22, x2, x2
	adds x19, x19, x21
	add v25.2d, v24.2d, v1.2d
	adc x20, x20, x22
	mul x21, x12, x17
	umulh x22, x12, x17
	sub v26.2d, v25.2d, v19.2d
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x13, x16
	umulh x22, x13, x16
	ldr q0, [x26, #448]
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x14, x15
	add v2.2d, v0.2d, v3.2d
	umulh x22, x14, x15
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x24, #280]
	sub v4.2d, v2.2d, v20.2d
	str x20, [x24, #392]
	mul x19, x1, x12
	umulh x20, x1, x12
	mul x21, x2, x11
	ldr q7, [x26, #464]
	umulh x22, x2, x11
	adds x19, x19, x21
	adc x20, x20, x22
	add v6.2d, v7.2d, v5.2d
	mul x21, x13, x17
	umulh x22, x13, x17
	adds x19, x19, x21
	adc x20, x20, x22
	sub v17.2d, v6.2d, v21.2d
	mul x21, x14, x16
	umulh x22, x14, x16
	adds x19, x19, x21
	ldr q24, [x26, #480]
	adc x20, x20, x22
	mul x21, x15, x7
	umulh x22, x15, x7
	adds x19, x19, x21
	add v1.2d, v24.2d, v16.2d
	adc x20, x20, x22
	str x19, [x24, #376]
	str x20, [x24, #320]
	sub v25.2d, v1.2d, v22.2d
	mul x19, x1, x13
	umulh x20, x1, x13
	mul x21, x2, x12
	umulh x22, x2, x12
	ldr q19, [x26, #496]
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x3, x3
	umulh x22, x3, x3
	add v0.2d, v19.2d, v18.2d
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x14, x17
	sub v3.2d, v0.2d, v23.2d
	umulh x22, x14, x17
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x15, x16
	zip1 v2.2d, v25.2d, v26.2d
	umulh x22, x15, x16
	adds x19, x19, x21
	adc x20, x20, x22
	ext v20.16b, v25.16b, v4.16b, #8
	str x19, [x24, #304]
	str x20, [x24, #328]
	mul x19, x1, x14
	umulh x20, x1, x14
	zip1 v7.2d, v3.2d, v17.2d
	mul x21, x2, x13
	umulh x22, x2, x13
	adds x19, x19, x21
	zip2 v5.2d, v17.2d, v26.2d
	adc x20, x20, x22
	mul x21, x3, x12
	umulh x22, x3, x12
	adds x19, x19, x21
	ext v6.16b, v4.16b, v4.16b, #8
	adc x20, x20, x22
	mul x21, x15, x17
	umulh x22, x15, x17
	adds x19, x19, x21
	ushl v21.2d, v5.2d, v29.2d
	adc x20, x20, x22
	mul x21, x16, x8
	umulh x22, x16, x8
	and v24.16b, v26.16b, v30.16b
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x24, #312]
	str x20, [x24, #416]
	usra v24.2d, v2.2d, #58
	mul x19, x1, x15
	umulh x20, x1, x15
	mul x21, x2, x14
	and v16.16b, v4.16b, v30.16b
	umulh x22, x2, x14
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x3, x13
	usra v16.2d, v20.2d, #58
	umulh x22, x3, x13
	adds x19, x19, x21
	adc x20, x20, x22
	and v1.16b, v17.16b, v31.16b
	mul x21, x4, x4
	umulh x22, x4, x4
	adds x19, x19, x21
	adc x20, x20, x22
	usra v1.2d, v7.2d, #58
	mul x21, x16, x17
	umulh x22, x16, x17
	adds x19, x19, x21
	adc x20, x20, x22
	and v22.16b, v25.16b, v30.16b
	str x19, [x24, #400]
	str x20, [x24, #352]
	mul x19, x1, x16
	add v19.2d, v22.2d, v21.2d
	umulh x20, x1, x16
	mul x21, x2, x15
	umulh x22, x2, x15
	adds x19, x19, x21
	and v18.16b, v3.16b, v30.16b
	adc x20, x20, x22
	mul x21, x3, x14
	umulh x22, x3, x14
	usra v18.2d, v6.2d, #58
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x4, x13
	umulh x22, x4, x13
	shl v0.2d, v24.2d, #3
	adds x19, x19, x21
	adc x20, x20, x22
	mul x21, x17, x9
	shl v23.2d, v16.2d, #3
	umulh x22, x17, x9
	adds x19, x19, x21
	adc x20, x20, x22
	str x19, [x24, #336]
	shl v5.2d, v1.2d, #3
	str x20, [x24, #360]
	mul x19, x1, x17
	umulh x20, x1, x17
	mul x21, x2, x16
	shl v26.2d, v19.2d, #3
	umulh x22, x2, x16
	adds x19, x19, x21
	adc x20, x20, x22
	shl v2.2d, v18.2d, #3
	mul x21, x3, x15
	umulh x22, x3, x15
	adds x19, x19, x21
	adc x20, x20, x22
	stp q0, q23, [x0, #0]
	mul x21, x4, x14
	umulh x22, x4, x14
	adds x19, x19, x21
	stp q5, q26, [x0, #32]
	adc x20, x20, x22
	mul x21, x5, x5
	umulh x22, x5, x5
	adds x19, x19, x21
	str q2, [x0, #64]
	adc x20, x20, x22
	str x19, [x24, #344]
	str x20, [x24, #384]
	ldp x2, x3, [x0, #0]
	ldp q0, q1, [x24, #272]
	ldp x5, x6, [x0, #16]
	ldp x8, x9, [x0, #32]
	usra v1.2d, v0.2d, #6
	ldp x1, x4, [x0, #48]
	ldr x7, [x0, #64]
	ldp q2, q3, [x24, #304]
	ldp x13, x14, [x0, #224]
	ldp x10, x11, [x0, #240]
	ldr x12, [x0, #264]
	usra v3.2d, v2.2d, #6
	mul x15, x12, x7
	umulh x16, x12, x7
	ldp q4, q5, [x24, #336]
	mul x17, x13, x7
	umulh x19, x13, x7
	usra v5.2d, v4.2d, #6
	mul x20, x14, x7
	umulh x21, x14, x7
	mul x22, x11, x8
	ldp q6, q7, [x24, #368]
	umulh x23, x11, x8
	adds x15, x15, x22
	ushl v16.2d, v7.2d, v27.2d
	adc x16, x16, x23
	mul x22, x12, x8
	usra v16.2d, v6.2d, #6
	umulh x23, x12, x8
	adds x17, x17, x22
	adc x19, x19, x23
	ldp q17, q18, [x24, #400]
	mul x22, x13, x8
	umulh x23, x13, x8
	usra v18.2d, v17.2d, #6
	adds x20, x20, x22
	adc x21, x21, x23
	stp q1, q3, [x26, #112]
	mul x22, x10, x9
	umulh x23, x10, x9
	adds x15, x15, x22
	stp q5, q16, [x26, #144]
	adc x16, x16, x23
	mul x22, x11, x9
	str q18, [x26, #176]
	umulh x23, x11, x9
	adds x17, x17, x22
	ldr q19, [x0, #0]
	adc x19, x19, x23
	mul x22, x12, x9
	umulh x23, x12, x9
	ushr v20.2d, v19.2d, #3
	adds x20, x20, x22
	adc x21, x21, x23
	ldr q21, [x0, #16]
	stp x17, x20, [x24, #128]
	stp x16, x19, [x24, #144]
	stp x15, x21, [x24, #160]
	ushr v22.2d, v21.2d, #3
	ldp x13, x14, [x0, #208]
	ldp x10, x11, [x0, #224]
	ldr q23, [x0, #32]
	ldr x12, [x0, #256]
	mul x15, x12, x4
	ushr v24.2d, v23.2d, #3
	umulh x16, x12, x4
	mul x17, x13, x4
	umulh x19, x13, x4
	ldr q25, [x0, #48]
	mul x20, x14, x4
	umulh x21, x14, x4
	ushr v26.2d, v25.2d, #3
	mul x22, x11, x5
	umulh x23, x11, x5
	ldr q0, [x0, #64]
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x12, x5
	ushr v2.2d, v0.2d, #3
	umulh x23, x12, x5
	adds x17, x17, x22
	ldp q4, q7, [x26, #32]
	adc x19, x19, x23
	mul x22, x13, x5
	ldp q6, q17, [x26, #64]
	umulh x23, x13, x5
	adds x20, x20, x22
	adc x21, x21, x23
	ldr q1, [x26, #96]
	mul x22, x10, x6
	umulh x23, x10, x6
	ldr q3, [x26, #272]
	adds x15, x15, x22
	adc x16, x16, x23
	add v5.2d, v3.2d, v20.2d
	mul x22, x11, x6
	umulh x23, x11, x6
	adds x17, x17, x22
	shl v16.2d, v20.2d, #1
	adc x19, x19, x23
	mul x22, x12, x6
	add v18.2d, v5.2d, v16.2d
	umulh x23, x12, x6
	adds x20, x20, x22
	add v19.2d, v18.2d, v4.2d
	adc x21, x21, x23
	stp x17, x20, [x24, #176]
	stp x16, x19, [x24, #192]
	ldr q21, [x26, #288]
	stp x15, x21, [x24, #208]
	ldp x13, x14, [x0, #192]
	add v23.2d, v21.2d, v22.2d
	ldp x10, x11, [x0, #208]
	ldr x12, [x0, #280]
	mul x15, x12, x1
	shl v25.2d, v22.2d, #1
	umulh x16, x12, x1
	mul x17, x13, x1
	add v0.2d, v23.2d, v25.2d
	umulh x19, x13, x1
	mul x20, x14, x1
	add v3.2d, v0.2d, v7.2d
	umulh x21, x14, x1
	mul x22, x11, x2
	umulh x23, x11, x2
	ldr q20, [x26, #304]
	adds x15, x15, x22
	adc x16, x16, x23
	add v5.2d, v20.2d, v24.2d
	mul x22, x12, x2
	umulh x23, x12, x2
	shl v16.2d, v24.2d, #1
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x13, x2
	add v18.2d, v5.2d, v16.2d
	umulh x23, x13, x2
	adds x20, x20, x22
	add v4.2d, v18.2d, v6.2d
	adc x21, x21, x23
	mul x22, x10, x3
	ldr q21, [x26, #320]
	umulh x23, x10, x3
	adds x15, x15, x22
	adc x16, x16, x23
	add v22.2d, v21.2d, v26.2d
	mul x22, x11, x3
	umulh x23, x11, x3
	shl v23.2d, v26.2d, #1
	adds x17, x17, x22
	adc x19, x19, x23
	add v25.2d, v22.2d, v23.2d
	mul x22, x12, x3
	umulh x23, x12, x3
	adds x20, x20, x22
	add v0.2d, v25.2d, v17.2d
	adc x21, x21, x23
	stp x17, x20, [x24, #224]
	ldr q7, [x26, #336]
	stp x16, x19, [x24, #240]
	stp x15, x21, [x24, #256]
	add v20.2d, v7.2d, v2.2d
	sub x22, x1, x4
	sub x1, x7, x1
	sub x4, x4, x7
	shl v24.2d, v2.2d, #1
	add x7, x22, #0
	sub x22, x2, x5
	add v5.2d, v20.2d, v24.2d
	sub x2, x8, x2
	sub x5, x5, x8
	add x8, x22, #0
	add v16.2d, v5.2d, v1.2d
	sub x22, x3, x6
	sub x3, x9, x3
	zip1 v18.2d, v0.2d, v19.2d
	sub x6, x6, x9
	add x9, x22, #0
	ext v6.16b, v0.16b, v3.16b, #8
	ldp x10, x11, [x0, #160]
	ldp x13, x14, [x0, #176]
	ldr x12, [x0, #272]
	zip1 v21.2d, v16.2d, v4.2d
	mul x15, x12, x4
	smulh x16, x12, x4
	zip2 v26.2d, v4.2d, v19.2d
	mul x17, x13, x4
	smulh x19, x13, x4
	ext v22.16b, v3.16b, v3.16b, #8
	mul x20, x14, x4
	smulh x21, x14, x4
	mul x22, x11, x5
	ushl v23.2d, v26.2d, v29.2d
	smulh x23, x11, x5
	adds x15, x15, x22
	and v25.16b, v19.16b, v30.16b
	adc x16, x16, x23
	mul x22, x12, x5
	usra v25.2d, v18.2d, #58
	smulh x23, x12, x5
	adds x17, x17, x22
	adc x19, x19, x23
	and v17.16b, v3.16b, v30.16b
	mul x22, x13, x5
	smulh x23, x13, x5
	usra v17.2d, v6.2d, #58
	adds x20, x20, x22
	adc x21, x21, x23
	and v7.16b, v4.16b, v31.16b
	mul x22, x10, x6
	smulh x23, x10, x6
	adds x15, x15, x22
	usra v7.2d, v21.2d, #58
	adc x16, x16, x23
	mul x22, x11, x6
	and v2.16b, v0.16b, v30.16b
	smulh x23, x11, x6
	adds x17, x17, x22
	add v20.2d, v2.2d, v23.2d
	adc x19, x19, x23
	mul x22, x12, x6
	smulh x23, x12, x6
	and v24.16b, v16.16b, v30.16b
	adds x20, x20, x22
	adc x21, x21, x23
	usra v24.2d, v22.2d, #58
	stp x17, x20, [x0, #496]
	stp x16, x19, [x24, #0]
	stp x15, x21, [x24, #16]
	shl v5.2d, v25.2d, #3
	ldp x13, x14, [x0, #80]
	ldr x12, [x0, #128]
	shl v1.2d, v17.2d, #3
	ldp x10, x11, [x0, #176]
	mul x15, x12, x1
	shl v26.2d, v7.2d, #3
	smulh x16, x12, x1
	mul x17, x13, x1
	smulh x19, x13, x1
	shl v19.2d, v20.2d, #3
	mul x20, x14, x1
	smulh x21, x14, x1
	shl v18.2d, v24.2d, #3
	mul x22, x11, x2
	smulh x23, x11, x2
	stp q5, q1, [x25, #128]
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x12, x2
	stp q26, q19, [x25, #160]
	smulh x23, x12, x2
	adds x17, x17, x22
	str q18, [x25, #192]
	adc x19, x19, x23
	mul x22, x13, x2
	add v3.2d, v1.2d, v1.2d
	smulh x23, x13, x2
	adds x20, x20, x22
	adc x21, x21, x23
	str q3, [x25, #208]
	mul x22, x10, x3
	smulh x23, x10, x3
	add v6.2d, v26.2d, v26.2d
	adds x15, x15, x22
	adc x16, x16, x23
	str q6, [x25, #224]
	mul x22, x11, x3
	smulh x23, x11, x3
	adds x17, x17, x22
	add v4.2d, v5.2d, v1.2d
	adc x19, x19, x23
	mul x22, x12, x3
	add v21.2d, v4.2d, v26.2d
	smulh x23, x12, x3
	adds x20, x20, x22
	str q21, [x25, #240]
	adc x21, x21, x23
	stp x17, x20, [x24, #32]
	stp x16, x19, [x24, #48]
	add v0.2d, v21.2d, v26.2d
	stp x15, x21, [x24, #64]
	ldp x10, x11, [x0, #80]
	str q0, [x25, #256]
	ldp x13, x14, [x0, #96]
	ldr x12, [x0, #136]
	mul x15, x12, x7
	add v2.2d, v0.2d, v1.2d
	smulh x16, x12, x7
	mul x17, x13, x7
	str q2, [x25, #272]
	smulh x19, x13, x7
	mul x20, x14, x7
	add v23.2d, v2.2d, v5.2d
	smulh x21, x14, x7
	mul x22, x11, x8
	smulh x23, x11, x8
	str q23, [x25, #288]
	adds x15, x15, x22
	adc x16, x16, x23
	ext v16.16b, v19.16b, v19.16b, #8
	mul x22, x12, x8
	smulh x23, x12, x8
	add v22.2d, v19.2d, v16.2d
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x13, x8
	add v25.2d, v22.2d, v18.2d
	smulh x23, x13, x8
	adds x20, x20, x22
	add v17.2d, v25.2d, v18.2d
	adc x21, x21, x23
	mul x22, x10, x9
	add v7.2d, v17.2d, v16.2d
	smulh x23, x10, x9
	adds x15, x15, x22
	adc x16, x16, x23
	zip1 v20.2d, v17.2d, v7.2d
	mul x22, x11, x9
	smulh x23, x11, x9
	str q20, [x25, #304]
	adds x17, x17, x22
	adc x19, x19, x23
	add v24.2d, v18.2d, v18.2d
	mul x22, x12, x9
	smulh x23, x12, x9
	adds x20, x20, x22
	zip1 v3.2d, v24.2d, v25.2d
	adc x21, x21, x23
	stp x17, x20, [x24, #80]
	str q3, [x25, #320]
	stp x16, x19, [x24, #96]
	stp x15, x21, [x24, #112]
	ldp x2, x3, [x0, #368]
	ldr q0, [x0, #496]
	ldp x5, x6, [x0, #384]
	ldp x8, x9, [x0, #400]
	ldp q1, q2, [x24, #0]
	ldp x1, x4, [x0, #416]
	ldr x7, [x0, #432]
	ldp x13, x14, [x25, #480]
	usra v1.2d, v0.2d, #6
	ldp x10, x11, [x25, #496]
	ldr x12, [x26, #8]
	ushl v3.2d, v2.2d, v28.2d
	mul x15, x12, x7
	umulh x16, x12, x7
	mul x17, x13, x7
	ldp q4, q5, [x24, #32]
	umulh x19, x13, x7
	mul x20, x14, x7
	ldr q6, [x24, #64]
	umulh x21, x14, x7
	mul x22, x11, x8
	umulh x23, x11, x8
	usra v5.2d, v4.2d, #6
	adds x15, x15, x22
	adc x16, x16, x23
	ushl v7.2d, v6.2d, v28.2d
	mul x22, x12, x8
	umulh x23, x12, x8
	adds x17, x17, x22
	ldp q16, q17, [x24, #80]
	adc x19, x19, x23
	mul x22, x13, x8
	ldr q18, [x24, #112]
	umulh x23, x13, x8
	adds x20, x20, x22
	adc x21, x21, x23
	usra v17.2d, v16.2d, #6
	mul x22, x10, x9
	umulh x23, x10, x9
	ushl v19.2d, v18.2d, v28.2d
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x11, x9
	ldp q20, q21, [x24, #128]
	umulh x23, x11, x9
	adds x17, x17, x22
	ldr q22, [x24, #160]
	adc x19, x19, x23
	mul x22, x12, x9
	umulh x23, x12, x9
	usra v21.2d, v20.2d, #6
	adds x20, x20, x22
	adc x21, x21, x23
	ushl v23.2d, v22.2d, v28.2d
	stp x17, x20, [x24, #416]
	stp x16, x19, [x24, #432]
	stp x15, x21, [x24, #448]
	ldp q24, q25, [x24, #176]
	ldp x13, x14, [x25, #464]
	ldp x10, x11, [x25, #480]
	ldr x12, [x26, #0]
	ldr q26, [x24, #208]
	mul x15, x12, x4
	umulh x16, x12, x4
	usra v25.2d, v24.2d, #6
	mul x17, x13, x4
	umulh x19, x13, x4
	mul x20, x14, x4
	ushl v0.2d, v26.2d, v28.2d
	umulh x21, x14, x4
	mul x22, x11, x5
	ldp q2, q4, [x24, #224]
	umulh x23, x11, x5
	adds x15, x15, x22
	adc x16, x16, x23
	ldr q6, [x24, #256]
	mul x22, x12, x5
	umulh x23, x12, x5
	usra v4.2d, v2.2d, #6
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x13, x5
	ushl v16.2d, v6.2d, v28.2d
	umulh x23, x13, x5
	adds x20, x20, x22
	sub v18.2d, v1.2d, v5.2d
	adc x21, x21, x23
	mul x22, x10, x6
	umulh x23, x10, x6
	add v20.2d, v18.2d, v21.2d
	adds x15, x15, x22
	adc x16, x16, x23
	sub v22.2d, v3.2d, v7.2d
	mul x22, x11, x6
	umulh x23, x11, x6
	adds x17, x17, x22
	add v24.2d, v22.2d, v23.2d
	adc x19, x19, x23
	mul x22, x12, x6
	sub v26.2d, v17.2d, v1.2d
	umulh x23, x12, x6
	adds x20, x20, x22
	adc x21, x21, x23
	add v2.2d, v26.2d, v25.2d
	stp x17, x20, [x24, #464]
	stp x16, x19, [x24, #480]
	sub v6.2d, v19.2d, v3.2d
	stp x15, x21, [x24, #496]
	ldp x13, x14, [x25, #448]
	ldp x10, x11, [x25, #464]
	add v18.2d, v6.2d, v0.2d
	ldr x12, [x26, #24]
	mul x15, x12, x1
	umulh x16, x12, x1
	sub v21.2d, v5.2d, v17.2d
	mul x17, x13, x1
	umulh x19, x13, x1
	add v22.2d, v21.2d, v4.2d
	mul x20, x14, x1
	umulh x21, x14, x1
	mul x22, x11, x2
	sub v23.2d, v7.2d, v19.2d
	umulh x23, x11, x2
	adds x15, x15, x22
	add v1.2d, v23.2d, v16.2d
	adc x16, x16, x23
	mul x22, x12, x2
	umulh x23, x12, x2
	zip1 v26.2d, v24.2d, v18.2d
	adds x17, x17, x22
	adc x19, x19, x23
	zip2 v25.2d, v1.2d, v24.2d
	mul x22, x13, x2
	umulh x23, x13, x2
	adds x20, x20, x22
	ushl v3.2d, v25.2d, v27.2d
	adc x21, x21, x23
	mul x22, x10, x3
	add v6.2d, v26.2d, v3.2d
	umulh x23, x10, x3
	adds x15, x15, x22
	adc x16, x16, x23
	ext v0.16b, v18.16b, v18.16b, #8
	mul x22, x11, x3
	umulh x23, x11, x3
	add v5.2d, v1.2d, v0.2d
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x12, x3
	stp q20, q2, [x26, #192]
	umulh x23, x12, x3
	adds x20, x20, x22
	stp q22, q6, [x26, #224]
	adc x21, x21, x23
	stp x17, x20, [x25, #0]
	stp x16, x19, [x25, #16]
	str q5, [x26, #256]
	stp x15, x21, [x25, #32]
	sub x22, x1, x4
	ldp q17, q21, [x26, #112]
	sub x1, x7, x1
	sub x4, x4, x7
	add x7, x22, #0
	ldp q4, q7, [x26, #144]
	sub x22, x2, x5
	sub x2, x8, x2
	sub x5, x5, x8
	ldr q19, [x26, #176]
	add x8, x22, #0
	sub x22, x3, x6
	ldr q23, [x26, #272]
	sub x3, x9, x3
	sub x6, x6, x9
	add x9, x22, #0
	shl v16.2d, v20.2d, #1
	ldp x10, x11, [x25, #416]
	ldp x13, x14, [x25, #432]
	add v24.2d, v23.2d, v16.2d
	ldr x12, [x26, #16]
	mul x15, x12, x4
	smulh x16, x12, x4
	add v25.2d, v24.2d, v17.2d
	mul x17, x13, x4
	smulh x19, x13, x4
	ldr q26, [x26, #288]
	mul x20, x14, x4
	smulh x21, x14, x4
	mul x22, x11, x5
	shl v3.2d, v2.2d, #1
	smulh x23, x11, x5
	adds x15, x15, x22
	add v18.2d, v26.2d, v3.2d
	adc x16, x16, x23
	mul x22, x12, x5
	smulh x23, x12, x5
	add v1.2d, v18.2d, v21.2d
	adds x17, x17, x22
	adc x19, x19, x23
	ldr q0, [x26, #304]
	mul x22, x13, x5
	smulh x23, x13, x5
	adds x20, x20, x22
	shl v20.2d, v22.2d, #1
	adc x21, x21, x23
	mul x22, x10, x6
	add v23.2d, v0.2d, v20.2d
	smulh x23, x10, x6
	adds x15, x15, x22
	adc x16, x16, x23
	add v16.2d, v23.2d, v4.2d
	mul x22, x11, x6
	smulh x23, x11, x6
	ldr q24, [x26, #320]
	adds x17, x17, x22
	adc x19, x19, x23
	mul x22, x12, x6
	shl v17.2d, v6.2d, #1
	smulh x23, x12, x6
	adds x20, x20, x22
	adc x21, x21, x23
	add v2.2d, v24.2d, v17.2d
	stp x17, x20, [x24, #272]
	stp x16, x19, [x24, #288]
	add v26.2d, v2.2d, v7.2d
	stp x15, x21, [x24, #304]
	ldp x13, x14, [x25, #336]
	ldr x12, [x25, #384]
	ldr q3, [x26, #336]
	ldp x10, x11, [x25, #432]
	mul x15, x12, x1
	shl v18.2d, v5.2d, #1
	smulh x16, x12, x1
	mul x17, x13, x1
	smulh x19, x13, x1
	add v21.2d, v3.2d, v18.2d
	mul x20, x14, x1
	smulh x21, x14, x1
	add v22.2d, v21.2d, v19.2d
	mul x22, x11, x2
	smulh x23, x11, x2
	adds x15, x15, x22
	zip1 v0.2d, v26.2d, v25.2d
	adc x16, x16, x23
	mul x22, x12, x2
	ext v20.16b, v26.16b, v1.16b, #8
	smulh x23, x12, x2
	adds x17, x17, x22
	adc x19, x19, x23
	zip1 v23.2d, v22.2d, v16.2d
	mul x22, x13, x2
	smulh x23, x13, x2
	zip2 v4.2d, v16.2d, v25.2d
	adds x20, x20, x22
	adc x21, x21, x23
	mul x22, x10, x3
	ext v6.16b, v1.16b, v1.16b, #8
	smulh x23, x10, x3
	adds x15, x15, x22
	ushl v24.2d, v4.2d, v29.2d
	adc x16, x16, x23
	mul x22, x11, x3
	smulh x23, x11, x3
	and v17.16b, v25.16b, v30.16b
	adds x17, x17, x22
	adc x19, x19, x23
	usra v17.2d, v0.2d, #58
	mul x22, x12, x3
	smulh x23, x12, x3
	adds x20, x20, x22
	and v2.16b, v1.16b, v30.16b
	adc x21, x21, x23
	stp x17, x20, [x24, #320]
	stp x16, x19, [x24, #336]
	usra v2.2d, v20.2d, #58
	stp x15, x21, [x24, #352]
	ldp x10, x11, [x25, #336]
	and v7.16b, v16.16b, v31.16b
	ldp x13, x14, [x25, #352]
	ldr x12, [x25, #392]
	mul x15, x12, x7
	usra v7.2d, v23.2d, #58
	smulh x16, x12, x7
	mul x17, x13, x7
	and v5.16b, v26.16b, v30.16b
	smulh x19, x13, x7
	mul x20, x14, x7
	smulh x21, x14, x7
	add v3.2d, v5.2d, v24.2d
	mul x22, x11, x8
	smulh x23, x11, x8
	and v18.16b, v22.16b, v30.16b
	adds x15, x15, x22
	adc x16, x16, x23
	mul x22, x12, x8
	usra v18.2d, v6.2d, #58
	smulh x23, x12, x8
	adds x17, x17, x22
	shl v21.2d, v17.2d, #3
	adc x19, x19, x23
	mul x22, x13, x8
	smulh x23, x13, x8
	shl v19.2d, v2.2d, #3
	adds x20, x20, x22
	adc x21, x21, x23
	shl v4.2d, v7.2d, #3
	mul x22, x10, x9
	smulh x23, x10, x9
	adds x15, x15, x22
	shl v25.2d, v3.2d, #3
	adc x16, x16, x23
	mul x22, x11, x9
	shl v0.2d, v18.2d, #3
	smulh x23, x11, x9
	adds x17, x17, x22
	adc x19, x19, x23
	stp q21, q19, [x0, #368]
	mul x22, x12, x9
	smulh x23, x12, x9
	stp q4, q25, [x0, #400]
	adds x20, x20, x22
	adc x21, x21, x23
	stp x17, x20, [x24, #368]
	str q0, [x0, #432]
	stp x16, x19, [x24, #384]
	stp x15, x21, [x24, #400]
	ldp x2, x3, [x0, #368]
	ldp q0, q1, [x24, #272]
	ldr q2, [x24, #304]
	ldp x5, x6, [x0, #384]
	usra v1.2d, v0.2d, #6
	ldp x8, x9, [x0, #400]
	ushl v3.2d, v2.2d, v28.2d
	ldp x1, x4, [x0, #416]
	ldp q4, q5, [x24, #320]
	ldr x7, [x0, #432]
	ldr q6, [x24, #352]
	add x10, x2, x2
	usra v5.2d, v4.2d, #6
	add x11, x3, x3
	ushl v7.2d, v6.2d, v28.2d
	add x12, x4, x4
	ldp q16, q17, [x24, #368]
	add x13, x5, x5
	ldr q18, [x24, #400]
	add x14, x6, x6
	usra v17.2d, v16.2d, #6
	add x15, x7, x7
	ushl v19.2d, v18.2d, v28.2d
	add x16, x8, x8
	ldp q20, q21, [x24, #416]
	add x17, x9, x9
	ldr q22, [x24, #448]
	mul x19, x1, x1
	usra v21.2d, v20.2d, #6
	umulh x20, x1, x1
	ushl v23.2d, v22.2d, v28.2d
	mul x21, x10, x17
	ldp q24, q25, [x24, #464]
	umulh x22, x10, x17
	ldr q26, [x24, #496]
	adds x19, x19, x21
	usra v25.2d, v24.2d, #6
	adc x20, x20, x22
	ushl v0.2d, v26.2d, v28.2d
	mul x21, x11, x16
	ldp q2, q4, [x25, #0]
	umulh x22, x11, x16
	ldr q6, [x25, #32]
	adds x19, x19, x21
	usra v4.2d, v2.2d, #6
	adc x20, x20, x22
	ushl v16.2d, v6.2d, v28.2d
	mul x21, x12, x15
	sub v18.2d, v1.2d, v5.2d
	umulh x22, x12, x15
	add v20.2d, v18.2d, v21.2d
	adds x19, x19, x21
	sub v22.2d, v3.2d, v7.2d
	adc x20, x20, x22
	add v24.2d, v22.2d, v23.2d
	mul x21, x13, x14
	sub v26.2d, v17.2d, v1.2d
	add v2.2d, v26.2d, v25.2d
	umulh x22, x13, x14
	sub v6.2d, v19.2d, v3.2d
	adds x19, x19, x21
	add v18.2d, v6.2d, v0.2d
	adc x20, x20, x22
	sub v21.2d, v5.2d, v17.2d
	str x19, [x26, #128]
	add v22.2d, v21.2d, v4.2d
	str x20, [x26, #48]
	sub v23.2d, v7.2d, v19.2d
	mul x19, x1, x10
	add v1.2d, v23.2d, v16.2d
	umulh x20, x1, x10
	zip1 v26.2d, v24.2d, v18.2d
	mul x21, x11, x17
	zip2 v25.2d, v1.2d, v24.2d
	umulh x22, x11, x17
	ushl v3.2d, v25.2d, v27.2d
	adds x19, x19, x21
	add v6.2d, v26.2d, v3.2d
	adc x20, x20, x22
	ext v0.16b, v18.16b, v18.16b, #8
	mul x21, x12, x16
	add v5.2d, v1.2d, v0.2d
	umulh x22, x12, x16
	ldr q17, [x26, #272]
	adds x19, x19, x21
	add v21.2d, v17.2d, v20.2d
	adc x20, x20, x22
	ldr q4, [x26, #288]
	mul x21, x13, x15
	add v7.2d, v4.2d, v2.2d
	umulh x22, x13, x15
	ldr q19, [x26, #304]
	adds x19, x19, x21
	add v23.2d, v19.2d, v22.2d
	adc x20, x20, x22
	ldr q16, [x26, #320]
	mul x21, x14, x6
	add v24.2d, v16.2d, v6.2d
	umulh x22, x14, x6
	ldr q25, [x26, #336]
	adds x19, x19, x21
	add v26.2d, v25.2d, v5.2d
	adc x20, x20, x22
	zip1 v3.2d, v24.2d, v21.2d
	str x19, [x26, #32]
	ext v18.16b, v24.16b, v7.16b, #8
	str x20, [x26, #56]
	zip1 v1.2d, v26.2d, v23.2d
	mul x19, x1, x11
	zip2 v0.2d, v23.2d, v21.2d
	umulh x20, x1, x11
	ext v17.16b, v7.16b, v7.16b, #8
	mul x21, x2, x2
	ushl v20.2d, v0.2d, v29.2d
	and v4.16b, v21.16b, v30.16b
	umulh x22, x2, x2
	orr v2.16b, v4.16b, v4.16b
	adds x19, x19, x21
	usra v2.2d, v3.2d, #58
	adc x20, x20, x22
	and v19.16b, v7.16b, v30.16b
	mul x21, x12, x17
	orr v22.16b, v19.16b, v19.16b
	umulh x22, x12, x17
	usra v22.2d, v18.2d, #58
	adds x19, x19, x21
	and v16.16b, v23.16b, v31.16b
	adc x20, x20, x22
	orr v6.16b, v16.16b, v16.16b
	mul x21, x13, x16
	usra v6.2d, v1.2d, #58
	umulh x22, x13, x16
	and v25.16b, v24.16b, v30.16b
	adds x19, x19, x21
	add v5.2d, v25.2d, v20.2d
	adc x20, x20, x22
	and v0.16b, v26.16b, v30.16b
	mul x21, x14, x15
	orr v21.16b, v0.16b, v0.16b
	umulh x22, x14, x15
	usra v21.2d, v17.2d, #58
	adds x19, x19, x21
	shl v3.2d, v2.2d, #3
	adc x20, x20, x22
	shl v7.2d, v22.2d, #3
	str x19, [x26, #40]
	shl v18.2d, v6.2d, #3
	str x20, [x26, #152]
	shl v23.2d, v5.2d, #3
	mul x19, x1, x12
	shl v1.2d, v21.2d, #3
	umulh x20, x1, x12
	stp q3, q7, [x25, #336]
	mul x21, x2, x11
	stp q18, q23, [x25, #368]
	umulh x22, x2, x11
	str q1, [x25, #400]
	adds x19, x19, x21
	add v24.2d, v7.2d, v7.2d
	adc x20, x20, x22
	str q24, [x25, #416]
	mul x21, x13, x17
	add v26.2d, v18.2d, v18.2d
	umulh x22, x13, x17
	str q26, [x25, #432]
	adds x19, x19, x21
	add v17.2d, v3.2d, v7.2d
	adc x20, x20, x22
	add v2.2d, v17.2d, v18.2d
	str q2, [x25, #448]
	mul x21, x14, x16
	add v22.2d, v2.2d, v18.2d
	umulh x22, x14, x16
	str q22, [x25, #464]
	adds x19, x19, x21
	add v6.2d, v22.2d, v7.2d
	adc x20, x20, x22
	str q6, [x25, #480]
	mul x21, x15, x7
	add v5.2d, v6.2d, v3.2d
	umulh x22, x15, x7
	str q5, [x25, #496]
	adds x19, x19, x21
	ext v21.16b, v23.16b, v23.16b, #8
	adc x20, x20, x22
	add v24.2d, v23.2d, v21.2d
	str x19, [x26, #136]
	add v26.2d, v24.2d, v1.2d
	str x20, [x26, #80]
	add v17.2d, v26.2d, v1.2d
	mul x19, x1, x13
	add v2.2d, v17.2d, v21.2d
	umulh x20, x1, x13
	zip1 v18.2d, v17.2d, v2.2d
	mul x21, x2, x12
	str q18, [x26, #0]
	umulh x22, x2, x12
	add v22.2d, v1.2d, v1.2d
	adds x19, x19, x21
	zip1 v7.2d, v22.2d, v26.2d
	adc x20, x20, x22
	str q7, [x26, #16]
	mul x21, x3, x3
	ldr q6, [x0, #368]
	umulh x22, x3, x3
	ldr q3, [x0, #0]
	adds x19, x19, x21
	add v5.2d, v3.2d, v6.2d
	adc x20, x20, x22
	str q5, [x0, #0]
	mul x21, x14, x17
	ldr q23, [x26, #272]
	umulh x22, x14, x17
	usra v23.2d, v3.2d, #3
	adds x19, x19, x21
	ldr q24, [x0, #80]
	adc x20, x20, x22
	usra v23.2d, v24.2d, #3
	mul x21, x15, x16
	ushr v21.2d, v6.2d, #3
	umulh x22, x15, x16
	sub v17.2d, v23.2d, v21.2d
	adds x19, x19, x21
	ldr q2, [x0, #384]
	adc x20, x20, x22
	ldr q18, [x0, #16]
	add v1.2d, v18.2d, v2.2d
	str x19, [x26, #64]
	str q1, [x0, #16]
	str x20, [x26, #88]
	ldr q22, [x26, #288]
	mul x19, x1, x14
	usra v22.2d, v18.2d, #3
	umulh x20, x1, x14
	ldr q26, [x0, #96]
	mul x21, x2, x13
	usra v22.2d, v26.2d, #3
	umulh x22, x2, x13
	ushr v7.2d, v2.2d, #3
	adds x19, x19, x21
	sub v5.2d, v22.2d, v7.2d
	adc x20, x20, x22
	ldr q3, [x0, #400]
	mul x21, x3, x12
	ldr q24, [x0, #32]
	umulh x22, x3, x12
	add v6.2d, v24.2d, v3.2d
	adds x19, x19, x21
	str q6, [x0, #32]
	adc x20, x20, x22
	ldr q23, [x26, #304]
	mul x21, x15, x17
	usra v23.2d, v24.2d, #3
	umulh x22, x15, x17
	ldr q21, [x0, #112]
	adds x19, x19, x21
	usra v23.2d, v21.2d, #3
	adc x20, x20, x22
	ushr v1.2d, v3.2d, #3
	mul x21, x16, x8
	sub v18.2d, v23.2d, v1.2d
	umulh x22, x16, x8
	ldr q26, [x0, #416]
	adds x19, x19, x21
	ldr q2, [x0, #48]
	adc x20, x20, x22
	add v22.2d, v2.2d, v26.2d
	str x19, [x26, #72]
	str q22, [x0, #48]
	str x20, [x26, #176]
	ldr q7, [x26, #320]
	mul x19, x1, x15
	usra v7.2d, v2.2d, #3
	umulh x20, x1, x15
	ldr q6, [x0, #128]
	mul x21, x2, x14
	usra v7.2d, v6.2d, #3
	umulh x22, x2, x14
	ushr v24.2d, v26.2d, #3
	adds x19, x19, x21
	sub v21.2d, v7.2d, v24.2d
	ldr q3, [x0, #432]
	adc x20, x20, x22
	ldr q23, [x0, #64]
	mul x21, x3, x13
	add v1.2d, v23.2d, v3.2d
	umulh x22, x3, x13
	str q1, [x0, #64]
	adds x19, x19, x21
	ldr q22, [x26, #336]
	adc x20, x20, x22
	usra v22.2d, v23.2d, #3
	mul x21, x4, x4
	ldr q2, [x0, #144]
	umulh x22, x4, x4
	usra v22.2d, v2.2d, #3
	adds x19, x19, x21
	ushr v6.2d, v3.2d, #3
	adc x20, x20, x22
	sub v26.2d, v22.2d, v6.2d
	mul x21, x16, x17
	zip1 v7.2d, v21.2d, v17.2d
	umulh x22, x16, x17
	ext v24.16b, v21.16b, v5.16b, #8
	adds x19, x19, x21
	zip1 v1.2d, v26.2d, v18.2d
	adc x20, x20, x22
	zip2 v23.2d, v18.2d, v17.2d
	str x19, [x26, #160]
	ext v2.16b, v5.16b, v5.16b, #8
	str x20, [x26, #112]
	ushl v3.2d, v23.2d, v29.2d
	mul x19, x1, x16
	and v22.16b, v17.16b, v30.16b
	umulh x20, x1, x16
	usra v22.2d, v7.2d, #58
	mul x21, x2, x15
	and v6.16b, v5.16b, v30.16b
	umulh x22, x2, x15
	usra v6.2d, v24.2d, #58
	adds x19, x19, x21
	and v23.16b, v18.16b, v31.16b
	adc x20, x20, x22
	usra v23.2d, v1.2d, #58
	mul x21, x3, x14
	and v17.16b, v21.16b, v30.16b
	umulh x22, x3, x14
	add v7.2d, v17.2d, v3.2d
	adds x19, x19, x21
	and v5.16b, v26.16b, v30.16b
	adc x20, x20, x22
	usra v5.2d, v2.2d, #58
	mul x21, x4, x13
	shl v24.2d, v22.2d, #3
	umulh x22, x4, x13
	shl v18.2d, v6.2d, #3
	adds x19, x19, x21
	shl v1.2d, v23.2d, #3
	shl v21.2d, v7.2d, #3
	adc x20, x20, x22
	shl v17.2d, v5.2d, #3
	mul x21, x17, x9
	stp q24, q18, [x0, #80]
	umulh x22, x17, x9
	stp q1, q21, [x0, #112]
	adds x19, x19, x21
	str q17, [x0, #144]
	adc x20, x20, x22
	add v3.2d, v18.2d, v18.2d
	str x19, [x26, #96]
	str q3, [x0, #160]
	str x20, [x26, #120]
	add v26.2d, v1.2d, v1.2d
	mul x19, x1, x17
	str q26, [x0, #176]
	umulh x20, x1, x17
	add v2.2d, v24.2d, v18.2d
	mul x21, x2, x16
	add v22.2d, v2.2d, v1.2d
	umulh x22, x2, x16
	str q22, [x0, #192]
	adds x19, x19, x21
	add v6.2d, v22.2d, v1.2d
	adc x20, x20, x22
	str q6, [x0, #208]
	mul x21, x3, x15
	add v23.2d, v6.2d, v18.2d
	umulh x22, x3, x15
	str q23, [x0, #224]
	adds x19, x19, x21
	add v7.2d, v23.2d, v24.2d
	adc x20, x20, x22
	str q7, [x0, #240]
	mul x21, x4, x14
	ext v5.16b, v21.16b, v21.16b, #8
	umulh x22, x4, x14
	add v3.2d, v21.2d, v5.2d
	adds x19, x19, x21
	add v26.2d, v3.2d, v17.2d
	adc x20, x20, x22
	add v2.2d, v26.2d, v17.2d
	mul x21, x5, x5
	add v22.2d, v2.2d, v5.2d
	umulh x22, x5, x5
	zip1 v1.2d, v2.2d, v22.2d
	adds x19, x19, x21
	str q1, [x0, #256]
	adc x20, x20, x22
	add v6.2d, v17.2d, v17.2d
	str x19, [x26, #104]
	zip1 v18.2d, v6.2d, v26.2d
	str x20, [x26, #144]
	str q18, [x0, #272]
	ret
	.p2align 6

// The functions of `src/internal/vg_p521_add58.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_add58:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x30, [x0, #472]
	add x16, x0, #936
	ldp q0, q1, [x16, #0]
	ldp q2, q3, [x16, #32]
	ldr q4, [x16, #64]
	ext v5.16b, v0.16b, v1.16b, #8
	ext v6.16b, v3.16b, v4.16b, #8
	ext v7.16b, v1.16b, v1.16b, #8
	zip1 v16.2d, v0.2d, v7.2d
	zip1 v17.2d, v16.2d, v5.2d
	ext v18.16b, v16.16b, v2.16b, #8
	zip1 v19.2d, v3.2d, v6.2d
	zip2 v20.2d, v6.2d, v5.2d
	ext v21.16b, v2.16b, v2.16b, #8
	ushl v22.2d, v20.2d, v29.2d
	and v23.16b, v5.16b, v30.16b
	usra v23.2d, v17.2d, #58
	and v24.16b, v2.16b, v30.16b
	usra v24.2d, v18.2d, #58
	and v25.16b, v6.16b, v31.16b
	usra v25.2d, v19.2d, #58
	and v26.16b, v16.16b, v30.16b
	add v1.2d, v26.2d, v22.2d
	and v0.16b, v3.16b, v30.16b
	usra v0.2d, v21.2d, #58
	shl v7.2d, v23.2d, #3
	shl v20.2d, v24.2d, #3
	shl v5.2d, v25.2d, #3
	shl v17.2d, v1.2d, #3
	shl v2.2d, v0.2d, #3
	str q7, [x0, #2256]
	str q20, [x0, #2272]
	str q5, [x0, #2288]
	str q17, [x0, #2304]
	str q2, [x0, #2320]
	ldp q18, q6, [x16, #80]
	ldp q19, q16, [x16, #112]
	ext v26.16b, v4.16b, v6.16b, #8
	ext v22.16b, v6.16b, v19.16b, #8
	ext v3.16b, v19.16b, v19.16b, #8
	zip1 v21.2d, v26.2d, v18.2d
	ext v23.16b, v26.16b, v22.16b, #8
	zip1 v24.2d, v3.2d, v16.2d
	zip2 v25.2d, v16.2d, v18.2d
	ext v1.16b, v22.16b, v22.16b, #8
	ushl v0.2d, v25.2d, v29.2d
	and v7.16b, v18.16b, v30.16b
	usra v7.2d, v21.2d, #58
	and v20.16b, v22.16b, v30.16b
	usra v20.2d, v23.2d, #58
	and v5.16b, v16.16b, v31.16b
	usra v5.2d, v24.2d, #58
	and v17.16b, v26.16b, v30.16b
	add v2.2d, v17.2d, v0.2d
	and v4.16b, v3.16b, v30.16b
	usra v4.2d, v1.2d, #58
	shl v6.2d, v7.2d, #3
	shl v19.2d, v20.2d, #3
	shl v25.2d, v5.2d, #3
	shl v18.2d, v2.2d, #3
	shl v21.2d, v4.2d, #3
	stp q6, q19, [x0, #288]
	stp q25, q18, [x0, #320]
	str q21, [x0, #352]
	ldr q0, [x0, #1360]
	ushr v1.2d, v0.2d, #3
	ldr q2, [x0, #1376]
	ushr v3.2d, v2.2d, #3
	ldr q4, [x0, #1392]
	ushr v5.2d, v4.2d, #3
	ldr q6, [x0, #1408]
	ushr v7.2d, v6.2d, #3
	ldr q16, [x0, #1424]
	ushr v17.2d, v16.2d, #3
	shl v18.2d, v1.2d, #1
	add v19.2d, v1.2d, v18.2d
	shl v20.2d, v3.2d, #1
	add v21.2d, v3.2d, v20.2d
	shl v22.2d, v5.2d, #1
	add v23.2d, v5.2d, v22.2d
	shl v24.2d, v7.2d, #1
	add v25.2d, v7.2d, v24.2d
	shl v26.2d, v17.2d, #1
	add v0.2d, v17.2d, v26.2d
	zip1 v2.2d, v25.2d, v19.2d
	ext v4.16b, v25.16b, v21.16b, #8
	zip1 v6.2d, v0.2d, v23.2d
	zip2 v16.2d, v23.2d, v19.2d
	ext v1.16b, v21.16b, v21.16b, #8
	ushl v18.2d, v16.2d, v29.2d
	and v3.16b, v19.16b, v30.16b
	usra v3.2d, v2.2d, #58
	and v20.16b, v21.16b, v30.16b
	usra v20.2d, v4.2d, #58
	and v5.16b, v23.16b, v31.16b
	usra v5.2d, v6.2d, #58
	and v22.16b, v25.16b, v30.16b
	add v7.2d, v22.2d, v18.2d
	and v24.16b, v0.16b, v30.16b
	usra v24.2d, v1.2d, #58
	shl v17.2d, v3.2d, #3
	shl v26.2d, v20.2d, #3
	shl v16.2d, v5.2d, #3
	shl v19.2d, v7.2d, #3
	shl v2.2d, v24.2d, #3
	stp q17, q26, [x0, #0]
	stp q16, q19, [x0, #32]
	str q2, [x0, #64]
	add x23, x0, #1360
	add x22, x0, #0
	add x24, x0, #784
	add x25, x0, #496
	add x26, x0, #2048
	bl {vg_p521_mulfin58}
	ldr q5, [x0, #1808]
	ldr q6, [x0, #1824]
	ldr q7, [x0, #1840]
	ldr q16, [x0, #1856]
	ldr q17, [x0, #1872]
	orr v0.16b, v5.16b, v5.16b
	orr v1.16b, v6.16b, v6.16b
	orr v2.16b, v7.16b, v7.16b
	orr v3.16b, v16.16b, v16.16b
	orr v4.16b, v17.16b, v17.16b
	movi v26.2d, #0
	add x25, x0, #784
	add x26, x0, #80
	bl {vg_p521_fin58}
	add x23, x0, #80
	add x22, x0, #2256
	add x24, x0, #496
	add x25, x0, #784
	add x26, x0, #2048
	bl {vg_p521_mulfin58}
	ldr q5, [x0, #1152]
	ushr v6.2d, v5.2d, #3
	ldr q7, [x0, #1168]
	ushr v16.2d, v7.2d, #3
	ldr q17, [x0, #1184]
	ushr v18.2d, v17.2d, #3
	ldr q19, [x0, #1200]
	ushr v20.2d, v19.2d, #3
	ldr q21, [x0, #1216]
	ushr v22.2d, v21.2d, #3
	ldr q23, [x0, #1888]
	sub v24.2d, v23.2d, v6.2d
	ldr q25, [x0, #1904]
	sub v5.2d, v25.2d, v16.2d
	ldr q7, [x0, #1920]
	sub v17.2d, v7.2d, v18.2d
	ldr q19, [x0, #1936]
	sub v21.2d, v19.2d, v20.2d
	ldr q23, [x0, #1952]
	sub v6.2d, v23.2d, v22.2d
	orr v0.16b, v24.16b, v24.16b
	orr v1.16b, v5.16b, v5.16b
	orr v2.16b, v17.16b, v17.16b
	orr v3.16b, v21.16b, v21.16b
	orr v4.16b, v6.16b, v6.16b
	movi v26.2d, #0
	add x23, x0, #80
	add x22, x0, #0
	add x24, x0, #784
	add x25, x0, #496
	add x26, x0, #1568
	bl {vg_p521_mulfin58}
	ldr q0, [x0, #1568]
	ldr q1, [x0, #1584]
	ldr q2, [x0, #1600]
	ldr q3, [x0, #1616]
	ldr q4, [x0, #1632]
	shl v5.2d, v0.2d, #1
	add v6.2d, v0.2d, v5.2d
	shl v7.2d, v1.2d, #1
	add v16.2d, v1.2d, v7.2d
	shl v17.2d, v2.2d, #1
	add v18.2d, v2.2d, v17.2d
	shl v19.2d, v3.2d, #1
	add v20.2d, v3.2d, v19.2d
	shl v21.2d, v4.2d, #1
	add v22.2d, v4.2d, v21.2d
	str q6, [x0, #2256]
	str q16, [x0, #2272]
	str q18, [x0, #2288]
	str q20, [x0, #2304]
	str q22, [x0, #2320]
	ldr q5, [x0, #1808]
	ldr q6, [x0, #1824]
	ldr q7, [x0, #1840]
	ldr q16, [x0, #1856]
	ldr q17, [x0, #1872]
	orr v0.16b, v5.16b, v5.16b
	orr v1.16b, v6.16b, v6.16b
	orr v2.16b, v7.16b, v7.16b
	orr v3.16b, v16.16b, v16.16b
	orr v4.16b, v17.16b, v17.16b
	movi v26.2d, #0
	add x23, x0, #1568
	add x22, x0, #2256
	add x24, x0, #496
	add x25, x0, #784
	add x26, x0, #2048
	bl {vg_p521_mulfin58}
	ldr q5, [x0, #1808]
	ldr q6, [x0, #1824]
	ldr q7, [x0, #1840]
	ldr q16, [x0, #1856]
	ldr q17, [x0, #1872]
	orr v0.16b, v5.16b, v5.16b
	orr v1.16b, v6.16b, v6.16b
	orr v2.16b, v7.16b, v7.16b
	orr v3.16b, v16.16b, v16.16b
	orr v4.16b, v17.16b, v17.16b
	movi v26.2d, #0
	add x23, x0, #2048
	add x22, x0, #288
	add x24, x0, #784
	add x25, x0, #496
	add x26, x0, #80
	bl {vg_p521_mulfin58}
	ldr q5, [x0, #368]
	ushr v6.2d, v5.2d, #3
	ldr q7, [x0, #384]
	ushr v16.2d, v7.2d, #3
	ldr q17, [x0, #400]
	ushr v18.2d, v17.2d, #3
	ldr q19, [x0, #416]
	ushr v20.2d, v19.2d, #3
	ldr q21, [x0, #432]
	ushr v22.2d, v21.2d, #3
	ldr q23, [x0, #1808]
	add v24.2d, v23.2d, v6.2d
	shl v25.2d, v6.2d, #3
	add v5.2d, v24.2d, v25.2d
	ldr q7, [x0, #1824]
	add v17.2d, v7.2d, v16.2d
	shl v19.2d, v16.2d, #3
	add v21.2d, v17.2d, v19.2d
	ldr q23, [x0, #1840]
	add v6.2d, v23.2d, v18.2d
	shl v24.2d, v18.2d, #3
	add v25.2d, v6.2d, v24.2d
	ldr q7, [x0, #1856]
	add v16.2d, v7.2d, v20.2d
	shl v17.2d, v20.2d, #3
	add v19.2d, v16.2d, v17.2d
	ldr q23, [x0, #1872]
	add v18.2d, v23.2d, v22.2d
	shl v6.2d, v22.2d, #3
	add v24.2d, v18.2d, v6.2d
	orr v0.16b, v5.16b, v5.16b
	orr v1.16b, v21.16b, v21.16b
	orr v2.16b, v25.16b, v25.16b
	orr v3.16b, v19.16b, v19.16b
	orr v4.16b, v24.16b, v24.16b
	zip1 v26.2d, v27.2d, v27.2d
	add x23, x0, #1152
	add x22, x0, #80
	add x24, x0, #496
	add x25, x0, #784
	add x26, x0, #2256
	bl {vg_p521_mulfin58}
	ldr q5, [x0, #1808]
	ldr q6, [x0, #1824]
	ldr q7, [x0, #1840]
	ldr q16, [x0, #1856]
	ldr q17, [x0, #1872]
	orr v0.16b, v5.16b, v5.16b
	orr v1.16b, v6.16b, v6.16b
	orr v2.16b, v7.16b, v7.16b
	orr v3.16b, v16.16b, v16.16b
	orr v4.16b, v17.16b, v17.16b
	movi v26.2d, #0
	add x23, x0, #1568
	add x22, x0, #0
	add x24, x0, #784
	add x25, x0, #496
	add x26, x0, #2048
	bl {vg_p521_mulfin58}
	ldr q5, [x0, #1808]
	ldr q6, [x0, #1824]
	ldr q7, [x0, #1840]
	ldr q16, [x0, #1856]
	ldr q17, [x0, #1872]
	orr v0.16b, v5.16b, v5.16b
	orr v1.16b, v6.16b, v6.16b
	orr v2.16b, v7.16b, v7.16b
	orr v3.16b, v16.16b, v16.16b
	orr v4.16b, v17.16b, v17.16b
	zip1 v26.2d, v27.2d, v27.2d
	add x23, x0, #1568
	add x22, x0, #80
	add x24, x0, #496
	add x25, x0, #784
	add x26, x0, #1360
	bl {vg_p521_mulfin58}
	ldr q5, [x0, #1808]
	ldr q6, [x0, #1824]
	ldr q7, [x0, #1840]
	ldr q16, [x0, #1856]
	ldr q17, [x0, #1872]
	orr v0.16b, v5.16b, v5.16b
	orr v1.16b, v6.16b, v6.16b
	orr v2.16b, v7.16b, v7.16b
	orr v3.16b, v16.16b, v16.16b
	orr v4.16b, v17.16b, v17.16b
	movi v26.2d, #0
	add x23, x0, #2256
	add x22, x0, #2256
	add x24, x0, #784
	add x25, x0, #496
	add x26, x0, #80
	bl {vg_p521_mulfin58}
	ldr q5, [x0, #80]
	ushr v6.2d, v5.2d, #3
	ldr q7, [x0, #96]
	ushr v16.2d, v7.2d, #3
	ldr q17, [x0, #112]
	ushr v18.2d, v17.2d, #3
	ldr q19, [x0, #128]
	ushr v20.2d, v19.2d, #3
	ldr q21, [x0, #144]
	ushr v22.2d, v21.2d, #3
	ldr q23, [x0, #2048]
	ushr v24.2d, v23.2d, #3
	ldr q25, [x0, #2064]
	ushr v5.2d, v25.2d, #3
	ldr q7, [x0, #2080]
	ushr v17.2d, v7.2d, #3
	ldr q19, [x0, #2096]
	ushr v21.2d, v19.2d, #3
	ldr q23, [x0, #2112]
	ushr v25.2d, v23.2d, #3
	ldr q7, [x0, #1888]
	shl v19.2d, v6.2d, #2
	sub v23.2d, v7.2d, v19.2d
	shl v6.2d, v24.2d, #3
	sub v7.2d, v23.2d, v6.2d
	ldr q19, [x0, #1904]
	shl v24.2d, v16.2d, #2
	sub v23.2d, v19.2d, v24.2d
	shl v6.2d, v5.2d, #3
	sub v16.2d, v23.2d, v6.2d
	ldr q19, [x0, #1920]
	shl v24.2d, v18.2d, #2
	sub v5.2d, v19.2d, v24.2d
	shl v23.2d, v17.2d, #3
	sub v6.2d, v5.2d, v23.2d
	ldr q18, [x0, #1936]
	shl v19.2d, v20.2d, #2
	sub v24.2d, v18.2d, v19.2d
	shl v17.2d, v21.2d, #3
	sub v5.2d, v24.2d, v17.2d
	ldr q23, [x0, #1952]
	shl v20.2d, v22.2d, #2
	sub v18.2d, v23.2d, v20.2d
	shl v19.2d, v25.2d, #3
	sub v21.2d, v18.2d, v19.2d
	orr v0.16b, v7.16b, v7.16b
	orr v1.16b, v16.16b, v16.16b
	orr v2.16b, v6.16b, v6.16b
	orr v3.16b, v5.16b, v5.16b
	orr v4.16b, v21.16b, v21.16b
	movi v26.2d, #0
	add x23, x0, #80
	add x22, x0, #368
	add x24, x0, #496
	add x25, x0, #784
	add x26, x0, #1152
	bl {vg_p521_mulfin58}
	ldr q0, [x0, #2048]
	ushr v1.2d, v0.2d, #3
	ldr q2, [x0, #2064]
	ushr v3.2d, v2.2d, #3
	ldr q4, [x0, #2080]
	ushr v5.2d, v4.2d, #3
	ldr q6, [x0, #2096]
	ushr v7.2d, v6.2d, #3
	ldr q16, [x0, #2112]
	ushr v17.2d, v16.2d, #3
	ldr q18, [x0, #1152]
	ushr v19.2d, v18.2d, #3
	ldr q20, [x0, #1168]
	ushr v21.2d, v20.2d, #3
	ldr q22, [x0, #1184]
	ushr v23.2d, v22.2d, #3
	ldr q24, [x0, #1200]
	ushr v25.2d, v24.2d, #3
	ldr q26, [x0, #1216]
	ushr v0.2d, v26.2d, #3
	ldr q2, [x0, #1808]
	shl v4.2d, v1.2d, #2
	add v6.2d, v2.2d, v4.2d
	sub v16.2d, v6.2d, v19.2d
	ldr q18, [x0, #1824]
	shl v20.2d, v3.2d, #2
	add v22.2d, v18.2d, v20.2d
	sub v24.2d, v22.2d, v21.2d
	ldr q26, [x0, #1840]
	shl v1.2d, v5.2d, #2
	add v2.2d, v26.2d, v1.2d
	sub v4.2d, v2.2d, v23.2d
	ldr q6, [x0, #1856]
	shl v19.2d, v7.2d, #2
	add v3.2d, v6.2d, v19.2d
	sub v18.2d, v3.2d, v25.2d
	ldr q20, [x0, #1872]
	shl v22.2d, v17.2d, #2
	add v21.2d, v20.2d, v22.2d
	sub v5.2d, v21.2d, v0.2d
	zip1 v26.2d, v18.2d, v16.2d
	ext v1.16b, v18.16b, v24.16b, #8
	zip1 v2.2d, v5.2d, v4.2d
	zip2 v23.2d, v4.2d, v16.2d
	ext v7.16b, v24.16b, v24.16b, #8
	ushl v6.2d, v23.2d, v29.2d
	and v19.16b, v16.16b, v30.16b
	usra v19.2d, v26.2d, #58
	and v3.16b, v24.16b, v30.16b
	usra v3.2d, v1.2d, #58
	and v25.16b, v4.16b, v31.16b
	usra v25.2d, v2.2d, #58
	and v17.16b, v18.16b, v30.16b
	add v20.2d, v17.2d, v6.2d
	and v22.16b, v5.16b, v30.16b
	usra v22.2d, v7.2d, #58
	shl v21.2d, v19.2d, #3
	shl v0.2d, v3.2d, #3
	shl v23.2d, v25.2d, #3
	shl v16.2d, v20.2d, #3
	shl v26.2d, v22.2d, #3
	stp q21, q0, [x0, #0]
	stp q23, q16, [x0, #32]
	str q26, [x0, #64]
	ldr q5, [x0, #1808]
	ldr q6, [x0, #1824]
	ldr q7, [x0, #1840]
	ldr q16, [x0, #1856]
	ldr q17, [x0, #1872]
	orr v0.16b, v5.16b, v5.16b
	orr v1.16b, v6.16b, v6.16b
	orr v2.16b, v7.16b, v7.16b
	orr v3.16b, v16.16b, v16.16b
	orr v4.16b, v17.16b, v17.16b
	movi v26.2d, #0
	add x23, x0, #2256
	add x22, x0, #0
	add x24, x0, #784
	add x25, x0, #496
	add x26, x0, #80
	bl {vg_p521_mulfin58}
	ldr q0, [x0, #80]
	ushr v1.2d, v0.2d, #3
	ldr q2, [x0, #96]
	ushr v3.2d, v2.2d, #3
	ldr q4, [x0, #112]
	ushr v5.2d, v4.2d, #3
	ldr q6, [x0, #128]
	ushr v7.2d, v6.2d, #3
	ldr q16, [x0, #144]
	ushr v17.2d, v16.2d, #3
	shl v18.2d, v1.2d, #2
	shl v19.2d, v3.2d, #2
	shl v20.2d, v5.2d, #2
	shl v21.2d, v7.2d, #2
	shl v22.2d, v17.2d, #2
	zip1 v23.2d, v21.2d, v18.2d
	ext v24.16b, v21.16b, v19.16b, #8
	zip1 v25.2d, v22.2d, v20.2d
	zip2 v26.2d, v20.2d, v18.2d
	ext v0.16b, v19.16b, v19.16b, #8
	ushl v2.2d, v26.2d, v29.2d
	and v4.16b, v18.16b, v30.16b
	usra v4.2d, v23.2d, #58
	and v6.16b, v19.16b, v30.16b
	usra v6.2d, v24.2d, #58
	and v16.16b, v20.16b, v31.16b
	usra v16.2d, v25.2d, #58
	and v1.16b, v21.16b, v30.16b
	add v3.2d, v1.2d, v2.2d
	and v5.16b, v22.16b, v30.16b
	usra v5.2d, v0.2d, #58
	shl v7.2d, v4.2d, #3
	shl v17.2d, v6.2d, #3
	shl v26.2d, v16.2d, #3
	shl v18.2d, v3.2d, #3
	shl v23.2d, v5.2d, #3
	stp q7, q17, [x0, #0]
	stp q26, q18, [x0, #32]
	str q23, [x0, #64]
	ldr q5, [x0, #0]
	ushr v6.2d, v5.2d, #3
	ldr q7, [x0, #16]
	ushr v16.2d, v7.2d, #3
	ldr q17, [x0, #32]
	ushr v18.2d, v17.2d, #3
	ldr q19, [x0, #48]
	ushr v20.2d, v19.2d, #3
	ldr q21, [x0, #64]
	ushr v22.2d, v21.2d, #3
	ldr q23, [x0, #1808]
	shl v24.2d, v6.2d, #1
	add v25.2d, v23.2d, v24.2d
	shl v5.2d, v6.2d, #4
	add v7.2d, v25.2d, v5.2d
	ldr q17, [x0, #1824]
	shl v19.2d, v16.2d, #1
	add v21.2d, v17.2d, v19.2d
	shl v23.2d, v16.2d, #4
	add v24.2d, v21.2d, v23.2d
	ldr q6, [x0, #1840]
	shl v25.2d, v18.2d, #1
	add v5.2d, v6.2d, v25.2d
	shl v17.2d, v18.2d, #4
	add v19.2d, v5.2d, v17.2d
	ldr q16, [x0, #1856]
	shl v21.2d, v20.2d, #1
	add v23.2d, v16.2d, v21.2d
	shl v6.2d, v20.2d, #4
	add v25.2d, v23.2d, v6.2d
	ldr q18, [x0, #1872]
	shl v5.2d, v22.2d, #1
	add v17.2d, v18.2d, v5.2d
	shl v16.2d, v22.2d, #4
	add v21.2d, v17.2d, v16.2d
	orr v0.16b, v7.16b, v7.16b
	orr v1.16b, v24.16b, v24.16b
	orr v2.16b, v19.16b, v19.16b
	orr v3.16b, v25.16b, v25.16b
	orr v4.16b, v21.16b, v21.16b
	zip1 v26.2d, v27.2d, v27.2d
	add x23, x0, #1360
	add x22, x0, #1360
	add x24, x0, #496
	add x25, x0, #784
	add x26, x0, #2048
	bl {vg_p521_mulfin58}
	ldr q0, [x0, #2048]
	ldr q1, [x0, #2064]
	ldr q2, [x0, #2080]
	ldr q3, [x0, #2096]
	ldr q4, [x0, #2112]
	stp q0, q1, [x0, #368]
	stp q2, q3, [x0, #400]
	str q4, [x0, #432]
	ldr q5, [x0, #1808]
	ldr q6, [x0, #1824]
	ldr q7, [x0, #1840]
	ldr q16, [x0, #1856]
	ldr q17, [x0, #1872]
	orr v0.16b, v5.16b, v5.16b
	orr v1.16b, v6.16b, v6.16b
	orr v2.16b, v7.16b, v7.16b
	orr v3.16b, v16.16b, v16.16b
	orr v4.16b, v17.16b, v17.16b
	movi v26.2d, #0
	add x25, x0, #496
	add x26, x0, #80
	bl {vg_p521_fin58}
	bl {vg_p521_start58}
	ldr x30, [x0, #472]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

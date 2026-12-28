// The functions of `src/internal/vg_p521_fin58.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_fin58:
	ldp q5, q6, [x25, #0]
	ldr q7, [x25, #32]
	usra v6.2d, v5.2d, #6
	ushl v16.2d, v7.2d, v28.2d
	ldp q17, q18, [x25, #48]
	ldr q19, [x25, #80]
	usra v18.2d, v17.2d, #6
	ushl v20.2d, v19.2d, v28.2d
	ldp q21, q22, [x25, #96]
	ldr q23, [x25, #128]
	usra v22.2d, v21.2d, #6
	ushl v24.2d, v23.2d, v28.2d
	ldp q25, q5, [x25, #144]
	ldr q7, [x25, #176]
	usra v5.2d, v25.2d, #6
	ushl v17.2d, v7.2d, v28.2d
	ldp q19, q21, [x25, #192]
	ldr q23, [x25, #224]
	usra v21.2d, v19.2d, #6
	ushl v25.2d, v23.2d, v28.2d
	ldp q7, q19, [x25, #240]
	ldr q23, [x25, #272]
	usra v19.2d, v7.2d, #6
	ushl v7.2d, v23.2d, v28.2d
	sub v23.2d, v6.2d, v18.2d
	add v23.2d, v23.2d, v5.2d
	sub v5.2d, v16.2d, v20.2d
	add v5.2d, v5.2d, v17.2d
	sub v17.2d, v22.2d, v6.2d
	add v6.2d, v17.2d, v21.2d
	sub v17.2d, v24.2d, v16.2d
	add v21.2d, v17.2d, v25.2d
	sub v16.2d, v18.2d, v22.2d
	add v17.2d, v16.2d, v19.2d
	sub v25.2d, v20.2d, v24.2d
	add v18.2d, v25.2d, v7.2d
	zip1 v22.2d, v5.2d, v21.2d
	zip2 v16.2d, v18.2d, v5.2d
	ushl v19.2d, v16.2d, v27.2d
	add v20.2d, v22.2d, v19.2d
	ext v24.16b, v21.16b, v21.16b, #8
	add v25.2d, v18.2d, v24.2d
	ushl v7.2d, v23.2d, v26.2d
	add v5.2d, v7.2d, v0.2d
	ushl v16.2d, v6.2d, v26.2d
	add v22.2d, v16.2d, v1.2d
	ushl v19.2d, v17.2d, v26.2d
	add v21.2d, v19.2d, v2.2d
	ushl v18.2d, v20.2d, v26.2d
	add v24.2d, v18.2d, v3.2d
	ushl v23.2d, v25.2d, v26.2d
	add v7.2d, v23.2d, v4.2d
	zip1 v6.2d, v24.2d, v5.2d
	ext v16.16b, v24.16b, v22.16b, #8
	zip1 v17.2d, v7.2d, v21.2d
	zip2 v19.2d, v21.2d, v5.2d
	ext v20.16b, v22.16b, v22.16b, #8
	ushl v18.2d, v19.2d, v29.2d
	and v25.16b, v5.16b, v30.16b
	usra v25.2d, v6.2d, #58
	and v23.16b, v22.16b, v30.16b
	usra v23.2d, v16.2d, #58
	and v19.16b, v21.16b, v31.16b
	usra v19.2d, v17.2d, #58
	and v5.16b, v24.16b, v30.16b
	add v6.2d, v5.2d, v18.2d
	and v22.16b, v7.16b, v30.16b
	usra v22.2d, v20.2d, #58
	shl v16.2d, v25.2d, #3
	shl v21.2d, v23.2d, #3
	shl v17.2d, v19.2d, #3
	shl v24.2d, v6.2d, #3
	shl v5.2d, v22.2d, #3
	stp q16, q21, [x26, #0]
	stp q17, q24, [x26, #32]
	str q5, [x26, #64]
	add v18.2d, v21.2d, v21.2d
	str q18, [x26, #80]
	add v7.2d, v17.2d, v17.2d
	str q7, [x26, #96]
	add v20.2d, v16.2d, v21.2d
	add v25.2d, v20.2d, v17.2d
	str q25, [x26, #112]
	add v23.2d, v25.2d, v17.2d
	str q23, [x26, #128]
	add v19.2d, v23.2d, v21.2d
	str q19, [x26, #144]
	add v6.2d, v19.2d, v16.2d
	str q6, [x26, #160]
	ext v22.16b, v24.16b, v24.16b, #8
	add v18.2d, v24.2d, v22.2d
	add v7.2d, v18.2d, v5.2d
	add v20.2d, v7.2d, v5.2d
	add v25.2d, v20.2d, v22.2d
	zip1 v17.2d, v20.2d, v25.2d
	str q17, [x26, #176]
	add v23.2d, v5.2d, v5.2d
	zip1 v21.2d, v23.2d, v7.2d
	str q21, [x26, #192]
	ret
	.p2align 6

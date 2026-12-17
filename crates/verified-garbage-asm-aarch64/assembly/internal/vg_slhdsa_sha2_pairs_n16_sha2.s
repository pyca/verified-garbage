// The functions of `src/internal/vg_slhdsa_sha2_pairs_n16_sha2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_pairs_n16_sha2:
	adrp x9, {VG_SHA256_K}
	add x9, x9, {VG_SHA256_K}
	adrp x13, {VG_SLHDSA_SHA2_F}
	add x13, x13, {VG_SLHDSA_SHA2_F}
	ldr q28, [x4, #3072]
	ldr q29, [x4, #3088]
20:
	add x12, x0, x1
	ldr q24, [x13, #0]
	sub x14, x2, #64
	cbnz x14, 21f
	ldr q7, [x13, #16]
	mov v23.16b, v7.16b
	ldr q26, [x13, #32]
	b 22f
21:
	ldr q7, [x0, #64]
	ldr q23, [x12, #64]
	ldr q26, [x13, #48]
22:
	ldr q4, [x0, #16]
	ldr q5, [x0, #32]
	ldr q6, [x0, #48]
	tbl v4.16b, {v4.16b, v5.16b}, v24.16b
	ext v5.16b, v5.16b, v6.16b, #10
	ext v6.16b, v6.16b, v7.16b, #10
	ext v7.16b, v7.16b, v26.16b, #10
	rev32 v7.16b, v7.16b
	mov v0.16b, v28.16b
	mov v1.16b, v29.16b
	rev32 v4.16b, v4.16b
	rev32 v5.16b, v5.16b
	rev32 v6.16b, v6.16b
	ldr q20, [x12, #16]
	ldr q21, [x12, #32]
	ldr q22, [x12, #48]
	tbl v20.16b, {v20.16b, v21.16b}, v24.16b
	ext v21.16b, v21.16b, v22.16b, #10
	ext v22.16b, v22.16b, v23.16b, #10
	ext v23.16b, v23.16b, v26.16b, #10
	rev32 v23.16b, v23.16b
	mov v16.16b, v28.16b
	mov v17.16b, v29.16b
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	rev32 v22.16b, v22.16b
	movz x10, #3, lsl #0
23:
	sub x14, x10, #3
	cbnz x14, 24f
	ldr q24, [x9, #0]
	ldr q25, [x9, #16]
	ldr q26, [x9, #32]
	ldr q27, [x9, #48]
	b 25f
24:
	sub x14, x10, #2
	cbnz x14, 26f
	ldr q24, [x9, #64]
	ldr q25, [x9, #80]
	ldr q26, [x9, #96]
	ldr q27, [x9, #112]
	b 27f
26:
	ldr q24, [x9, #128]
	ldr q25, [x9, #144]
	ldr q26, [x9, #160]
	ldr q27, [x9, #176]
27:
25:
	add v3.4s, v24.4s, v4.4s
	mov v2.16b, v0.16b
	add v19.4s, v24.4s, v20.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v4.4s, v5.4s
	sha256su0 v20.4s, v21.4s
	sha256su1 v4.4s, v6.4s, v7.4s
	sha256su1 v20.4s, v22.4s, v23.4s
	add v3.4s, v25.4s, v5.4s
	mov v2.16b, v0.16b
	add v19.4s, v25.4s, v21.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v5.4s, v6.4s
	sha256su0 v21.4s, v22.4s
	sha256su1 v5.4s, v7.4s, v4.4s
	sha256su1 v21.4s, v23.4s, v20.4s
	add v3.4s, v26.4s, v6.4s
	mov v2.16b, v0.16b
	add v19.4s, v26.4s, v22.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v6.4s, v7.4s
	sha256su0 v22.4s, v23.4s
	sha256su1 v6.4s, v4.4s, v5.4s
	sha256su1 v22.4s, v20.4s, v21.4s
	add v3.4s, v27.4s, v7.4s
	mov v2.16b, v0.16b
	add v19.4s, v27.4s, v23.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v7.4s, v4.4s
	sha256su0 v23.4s, v20.4s
	sha256su1 v7.4s, v5.4s, v6.4s
	sha256su1 v23.4s, v21.4s, v22.4s
	sub x10, x10, #1
	cbnz x10, 23b
	ldr q24, [x9, #192]
	ldr q25, [x9, #208]
	ldr q26, [x9, #224]
	ldr q27, [x9, #240]
	add v3.4s, v24.4s, v4.4s
	mov v2.16b, v0.16b
	add v19.4s, v24.4s, v20.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	add v3.4s, v25.4s, v5.4s
	mov v2.16b, v0.16b
	add v19.4s, v25.4s, v21.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	add v3.4s, v26.4s, v6.4s
	mov v2.16b, v0.16b
	add v19.4s, v26.4s, v22.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	add v3.4s, v27.4s, v7.4s
	add v19.4s, v27.4s, v23.4s
	sha256h q0, q1, v3.4s
	sha256h q16, q17, v19.4s
	add v0.4s, v0.4s, v28.4s
	rev32 v0.16b, v0.16b
	str q0, [x0, #48]
	add v16.4s, v16.4s, v28.4s
	rev32 v16.16b, v16.16b
	str q16, [x12, #48]
	add x0, x12, x1
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

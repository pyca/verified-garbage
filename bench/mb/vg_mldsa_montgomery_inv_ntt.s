// The functions of `src/internal/vg_mldsa_montgomery_inv_ntt.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_montgomery_inv_ntt:
	adrp x1, {VG_MLDSA_INV_FOLDED}
	add x1, x1, {VG_MLDSA_INV_FOLDED}
	movz w9, #57345, lsl #0
	movk w9, #127, lsl #16
	dup v31.4s, w9
	movz x11, #8, lsl #0
20:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	ldr q2, [x0, #32]
	ldr q3, [x0, #48]
	ldr q4, [x0, #64]
	ldr q5, [x0, #80]
	ldr q6, [x0, #96]
	ldr q7, [x0, #112]
	ldr q20, [x1, #0]
	ldr q21, [x1, #16]
	uzp2 v16.4s, v0.4s, v1.4s
	uzp1 v0.4s, v0.4s, v1.4s
	sub v1.4s, v0.4s, v16.4s
	add v0.4s, v0.4s, v16.4s
	sqdmulh v16.4s, v1.4s, v21.4s
	mul v1.4s, v1.4s, v20.4s
	mls v1.4s, v16.4s, v31.4s
	trn2 v16.4s, v0.4s, v1.4s
	trn1 v0.4s, v0.4s, v1.4s
	ldr q20, [x1, #32]
	ldr q21, [x1, #48]
	uzp2 v1.4s, v2.4s, v3.4s
	uzp1 v2.4s, v2.4s, v3.4s
	sub v3.4s, v2.4s, v1.4s
	add v2.4s, v2.4s, v1.4s
	sqdmulh v1.4s, v3.4s, v21.4s
	mul v3.4s, v3.4s, v20.4s
	mls v3.4s, v1.4s, v31.4s
	trn2 v1.4s, v2.4s, v3.4s
	trn1 v2.4s, v2.4s, v3.4s
	ldr q20, [x1, #64]
	ldr q21, [x1, #80]
	uzp2 v3.4s, v4.4s, v5.4s
	uzp1 v4.4s, v4.4s, v5.4s
	sub v5.4s, v4.4s, v3.4s
	add v4.4s, v4.4s, v3.4s
	sqdmulh v3.4s, v5.4s, v21.4s
	mul v5.4s, v5.4s, v20.4s
	mls v5.4s, v3.4s, v31.4s
	trn2 v3.4s, v4.4s, v5.4s
	trn1 v4.4s, v4.4s, v5.4s
	ldr q20, [x1, #96]
	ldr q21, [x1, #112]
	uzp2 v5.4s, v6.4s, v7.4s
	uzp1 v6.4s, v6.4s, v7.4s
	sub v7.4s, v6.4s, v5.4s
	add v6.4s, v6.4s, v5.4s
	sqdmulh v5.4s, v7.4s, v21.4s
	mul v7.4s, v7.4s, v20.4s
	mls v7.4s, v5.4s, v31.4s
	trn2 v5.4s, v6.4s, v7.4s
	trn1 v6.4s, v6.4s, v7.4s
	ldr q20, [x1, #128]
	ldr q21, [x1, #144]
	sub v7.4s, v0.4s, v16.4s
	add v0.4s, v0.4s, v16.4s
	sqdmulh v16.4s, v7.4s, v21.4s
	mul v7.4s, v7.4s, v20.4s
	mls v7.4s, v16.4s, v31.4s
	trn2 v16.2d, v0.2d, v7.2d
	trn1 v0.2d, v0.2d, v7.2d
	ldr q20, [x1, #160]
	ldr q21, [x1, #176]
	sub v7.4s, v2.4s, v1.4s
	add v2.4s, v2.4s, v1.4s
	sqdmulh v1.4s, v7.4s, v21.4s
	mul v7.4s, v7.4s, v20.4s
	mls v7.4s, v1.4s, v31.4s
	trn2 v1.2d, v2.2d, v7.2d
	trn1 v2.2d, v2.2d, v7.2d
	ldr q20, [x1, #192]
	ldr q21, [x1, #208]
	sub v7.4s, v4.4s, v3.4s
	add v4.4s, v4.4s, v3.4s
	sqdmulh v3.4s, v7.4s, v21.4s
	mul v7.4s, v7.4s, v20.4s
	mls v7.4s, v3.4s, v31.4s
	trn2 v3.2d, v4.2d, v7.2d
	trn1 v4.2d, v4.2d, v7.2d
	ldr q20, [x1, #224]
	ldr q21, [x1, #240]
	sub v7.4s, v6.4s, v5.4s
	add v6.4s, v6.4s, v5.4s
	sqdmulh v5.4s, v7.4s, v21.4s
	mul v7.4s, v7.4s, v20.4s
	mls v7.4s, v5.4s, v31.4s
	trn2 v5.2d, v6.2d, v7.2d
	trn1 v6.2d, v6.2d, v7.2d
	ldr q20, [x1, #256]
	ldr q21, [x1, #272]
	sub v7.4s, v0.4s, v16.4s
	add v0.4s, v0.4s, v16.4s
	sqdmulh v16.4s, v7.4s, v21.4s
	mul v7.4s, v7.4s, v20.4s
	mls v7.4s, v16.4s, v31.4s
	ldr q20, [x1, #288]
	ldr q21, [x1, #304]
	sub v16.4s, v2.4s, v1.4s
	add v2.4s, v2.4s, v1.4s
	sqdmulh v1.4s, v16.4s, v21.4s
	mul v16.4s, v16.4s, v20.4s
	mls v16.4s, v1.4s, v31.4s
	ldr q20, [x1, #320]
	ldr q21, [x1, #336]
	sub v1.4s, v4.4s, v3.4s
	add v4.4s, v4.4s, v3.4s
	sqdmulh v3.4s, v1.4s, v21.4s
	mul v1.4s, v1.4s, v20.4s
	mls v1.4s, v3.4s, v31.4s
	ldr q20, [x1, #352]
	ldr q21, [x1, #368]
	sub v3.4s, v6.4s, v5.4s
	add v6.4s, v6.4s, v5.4s
	sqdmulh v5.4s, v3.4s, v21.4s
	mul v3.4s, v3.4s, v20.4s
	mls v3.4s, v5.4s, v31.4s
	ldr q20, [x1, #384]
	ldr q21, [x1, #400]
	sub v5.4s, v0.4s, v2.4s
	add v0.4s, v0.4s, v2.4s
	sqdmulh v2.4s, v5.4s, v21.4s
	mul v5.4s, v5.4s, v20.4s
	mls v5.4s, v2.4s, v31.4s
	sub v2.4s, v7.4s, v16.4s
	add v7.4s, v7.4s, v16.4s
	sqdmulh v16.4s, v2.4s, v21.4s
	mul v2.4s, v2.4s, v20.4s
	mls v2.4s, v16.4s, v31.4s
	ldr q20, [x1, #416]
	ldr q21, [x1, #432]
	sub v16.4s, v4.4s, v6.4s
	add v4.4s, v4.4s, v6.4s
	sqdmulh v6.4s, v16.4s, v21.4s
	mul v16.4s, v16.4s, v20.4s
	mls v16.4s, v6.4s, v31.4s
	sub v6.4s, v1.4s, v3.4s
	add v1.4s, v1.4s, v3.4s
	sqdmulh v3.4s, v6.4s, v21.4s
	mul v6.4s, v6.4s, v20.4s
	mls v6.4s, v3.4s, v31.4s
	ldr q20, [x1, #448]
	ldr q21, [x1, #464]
	sub v3.4s, v0.4s, v4.4s
	add v0.4s, v0.4s, v4.4s
	sqdmulh v4.4s, v3.4s, v21.4s
	mul v3.4s, v3.4s, v20.4s
	mls v3.4s, v4.4s, v31.4s
	sub v4.4s, v7.4s, v1.4s
	add v7.4s, v7.4s, v1.4s
	sqdmulh v1.4s, v4.4s, v21.4s
	mul v4.4s, v4.4s, v20.4s
	mls v4.4s, v1.4s, v31.4s
	sub v1.4s, v5.4s, v16.4s
	add v5.4s, v5.4s, v16.4s
	sqdmulh v16.4s, v1.4s, v21.4s
	mul v1.4s, v1.4s, v20.4s
	mls v1.4s, v16.4s, v31.4s
	sub v16.4s, v2.4s, v6.4s
	add v2.4s, v2.4s, v6.4s
	sqdmulh v6.4s, v16.4s, v21.4s
	mul v16.4s, v16.4s, v20.4s
	mls v16.4s, v6.4s, v31.4s
	str q0, [x0, #0]
	str q7, [x0, #16]
	str q5, [x0, #32]
	str q2, [x0, #48]
	str q3, [x0, #64]
	str q4, [x0, #80]
	str q1, [x0, #96]
	str q16, [x0, #112]
	add x0, x0, #128
	add x1, x1, #480
	sub x11, x11, #1
	cbnz x11, 20b
	sub x0, x0, #1024
	add x2, x0, #0
	movz x12, #8, lsl #0
	ldr q27, [x1, #0]
	ldr q28, [x1, #32]
	dup v17.4s, v27.s[0]
	dup v18.4s, v28.s[0]
	dup v19.4s, v27.s[1]
	dup v20.4s, v28.s[1]
	dup v21.4s, v27.s[2]
	dup v22.4s, v28.s[2]
	dup v23.4s, v27.s[3]
	dup v24.4s, v28.s[3]
	ldr q27, [x1, #16]
	ldr q28, [x1, #48]
	dup v25.4s, v27.s[0]
	dup v26.4s, v28.s[0]
	trn2 v29.4s, v27.4s, v28.4s
	movz w9, #16382, lsl #0
	movk w9, #0, lsl #16
	dup v30.4s, w9
	movz w9, #3587, lsl #0
	movk w9, #64, lsl #16
	mov v30.s[1], w9
	movz w9, #24764, lsl #0
	movk w9, #123, lsl #16
	mov v30.s[2], w9
	movz w9, #39663, lsl #0
	movk w9, #31615, lsl #16
	mov v30.s[3], w9
21:
	ldr q0, [x2, #0]
	ldr q1, [x2, #128]
	ldr q2, [x2, #256]
	ldr q3, [x2, #384]
	ldr q4, [x2, #512]
	ldr q5, [x2, #640]
	ldr q6, [x2, #768]
	ldr q7, [x2, #896]
	sub v16.4s, v0.4s, v1.4s
	add v0.4s, v0.4s, v1.4s
	sqdmulh v1.4s, v16.4s, v18.4s
	mul v16.4s, v16.4s, v17.4s
	mls v16.4s, v1.4s, v31.4s
	sub v1.4s, v2.4s, v3.4s
	add v2.4s, v2.4s, v3.4s
	sqdmulh v3.4s, v1.4s, v20.4s
	mul v1.4s, v1.4s, v19.4s
	mls v1.4s, v3.4s, v31.4s
	sub v3.4s, v4.4s, v5.4s
	add v4.4s, v4.4s, v5.4s
	sqdmulh v5.4s, v3.4s, v22.4s
	mul v3.4s, v3.4s, v21.4s
	mls v3.4s, v5.4s, v31.4s
	sub v5.4s, v6.4s, v7.4s
	add v6.4s, v6.4s, v7.4s
	sqdmulh v7.4s, v5.4s, v24.4s
	mul v5.4s, v5.4s, v23.4s
	mls v5.4s, v7.4s, v31.4s
	sub v7.4s, v0.4s, v2.4s
	add v0.4s, v0.4s, v2.4s
	sqdmulh v2.4s, v7.4s, v26.4s
	mul v7.4s, v7.4s, v25.4s
	mls v7.4s, v2.4s, v31.4s
	sub v2.4s, v16.4s, v1.4s
	add v16.4s, v16.4s, v1.4s
	sqdmulh v1.4s, v2.4s, v26.4s
	mul v2.4s, v2.4s, v25.4s
	mls v2.4s, v1.4s, v31.4s
	dup v27.4s, v29.s[0]
	dup v28.4s, v29.s[1]
	sub v1.4s, v4.4s, v6.4s
	add v4.4s, v4.4s, v6.4s
	sqdmulh v6.4s, v1.4s, v28.4s
	mul v1.4s, v1.4s, v27.4s
	mls v1.4s, v6.4s, v31.4s
	sub v6.4s, v3.4s, v5.4s
	add v3.4s, v3.4s, v5.4s
	sqdmulh v5.4s, v6.4s, v28.4s
	mul v6.4s, v6.4s, v27.4s
	mls v6.4s, v5.4s, v31.4s
	dup v27.4s, v30.s[2]
	dup v28.4s, v30.s[3]
	sub v5.4s, v0.4s, v4.4s
	add v0.4s, v0.4s, v4.4s
	sqdmulh v4.4s, v5.4s, v28.4s
	mul v5.4s, v5.4s, v27.4s
	mls v5.4s, v4.4s, v31.4s
	sub v4.4s, v16.4s, v3.4s
	add v16.4s, v16.4s, v3.4s
	sqdmulh v3.4s, v4.4s, v28.4s
	mul v4.4s, v4.4s, v27.4s
	mls v4.4s, v3.4s, v31.4s
	sub v3.4s, v7.4s, v1.4s
	add v7.4s, v7.4s, v1.4s
	sqdmulh v1.4s, v3.4s, v28.4s
	mul v3.4s, v3.4s, v27.4s
	mls v3.4s, v1.4s, v31.4s
	sub v1.4s, v2.4s, v6.4s
	add v2.4s, v2.4s, v6.4s
	sqdmulh v6.4s, v1.4s, v28.4s
	mul v1.4s, v1.4s, v27.4s
	mls v1.4s, v6.4s, v31.4s
	dup v27.4s, v30.s[0]
	dup v28.4s, v30.s[1]
	sqdmulh v6.4s, v0.4s, v28.4s
	mul v0.4s, v0.4s, v27.4s
	mls v0.4s, v6.4s, v31.4s
	sqdmulh v6.4s, v16.4s, v28.4s
	mul v16.4s, v16.4s, v27.4s
	mls v16.4s, v6.4s, v31.4s
	sqdmulh v6.4s, v7.4s, v28.4s
	mul v7.4s, v7.4s, v27.4s
	mls v7.4s, v6.4s, v31.4s
	sqdmulh v6.4s, v2.4s, v28.4s
	mul v2.4s, v2.4s, v27.4s
	mls v2.4s, v6.4s, v31.4s
	add v6.4s, v0.4s, v31.4s
	umin v0.4s, v0.4s, v6.4s
	sub v6.4s, v0.4s, v31.4s
	umin v0.4s, v0.4s, v6.4s
	str q0, [x2, #0]
	add v6.4s, v16.4s, v31.4s
	umin v16.4s, v16.4s, v6.4s
	sub v6.4s, v16.4s, v31.4s
	umin v16.4s, v16.4s, v6.4s
	str q16, [x2, #128]
	add v6.4s, v7.4s, v31.4s
	umin v7.4s, v7.4s, v6.4s
	sub v6.4s, v7.4s, v31.4s
	umin v7.4s, v7.4s, v6.4s
	str q7, [x2, #256]
	add v6.4s, v2.4s, v31.4s
	umin v2.4s, v2.4s, v6.4s
	sub v6.4s, v2.4s, v31.4s
	umin v2.4s, v2.4s, v6.4s
	str q2, [x2, #384]
	add v6.4s, v5.4s, v31.4s
	umin v5.4s, v5.4s, v6.4s
	sub v6.4s, v5.4s, v31.4s
	umin v5.4s, v5.4s, v6.4s
	str q5, [x2, #512]
	add v6.4s, v4.4s, v31.4s
	umin v4.4s, v4.4s, v6.4s
	sub v6.4s, v4.4s, v31.4s
	umin v4.4s, v4.4s, v6.4s
	str q4, [x2, #640]
	add v6.4s, v3.4s, v31.4s
	umin v3.4s, v3.4s, v6.4s
	sub v6.4s, v3.4s, v31.4s
	umin v3.4s, v3.4s, v6.4s
	str q3, [x2, #768]
	add v6.4s, v1.4s, v31.4s
	umin v1.4s, v1.4s, v6.4s
	sub v6.4s, v1.4s, v31.4s
	umin v1.4s, v1.4s, v6.4s
	str q1, [x2, #896]
	add x2, x2, #16
	sub x12, x12, #1
	cbnz x12, 21b
	ret
	.p2align 6

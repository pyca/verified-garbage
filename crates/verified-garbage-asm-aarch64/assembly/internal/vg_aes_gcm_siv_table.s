// The functions of `src/internal/vg_aes_gcm_siv_table.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_siv_table:
	ldr q6, [x19, #64]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v24.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v24.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v24.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v24.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v25.16b, v5.16b, v7.16b
	ext v17.16b, v25.16b, v25.16b, #8
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v25.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v25.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v25.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v25.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v26.16b, v5.16b, v7.16b
	ext v18.16b, v26.16b, v26.16b, #8
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v25.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v25.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v25.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v25.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v27.16b, v5.16b, v7.16b
	ext v19.16b, v27.16b, v27.16b, #8
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v27.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v27.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v27.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v27.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v28.16b, v5.16b, v7.16b
	ext v20.16b, v28.16b, v28.16b, #8
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v27.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v27.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v27.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v27.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v29.16b, v5.16b, v7.16b
	ext v21.16b, v29.16b, v29.16b, #8
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v27.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v27.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v27.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v27.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v30.16b, v5.16b, v7.16b
	ext v22.16b, v30.16b, v30.16b, #8
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v27.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v27.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v27.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v27.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v31.16b, v5.16b, v7.16b
	ext v23.16b, v31.16b, v31.16b, #8
	str q24, [x19, #480]
	str q25, [x19, #496]
	str q26, [x19, #512]
	str q27, [x19, #528]
	str q28, [x19, #544]
	str q29, [x19, #560]
	str q30, [x19, #576]
	str q31, [x19, #592]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #608]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #624]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	ret
	.p2align 6

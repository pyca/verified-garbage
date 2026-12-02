// The functions of `src/internal/vg_aes_gcm_contiguous_tag_aes.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_contiguous_tag_aes:
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 20f
	cbz x14, 22f
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	lsl x9, x26, #3
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	mov v6.d[1], x9
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	movi v3.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	movi v5.2d, #0
	aese v28.16b, v29.16b
	pmull v7.1q, v6.1d, v24.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	eor v5.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v24.2d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v3.1d, v1.1d
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ext v3.16b, v3.16b, v3.16b, #8
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v3.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	pmull v7.1q, v4.1d, v1.1d
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	eor v5.16b, v5.16b, v4.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #208]
	eor v0.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
	b 23f
22:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	mov v6.d[1], x9
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	eor v6.16b, v6.16b, v0.16b
	aese v28.16b, v29.16b
	movi v3.2d, #0
	aesmc v28.16b, v28.16b
	movi v4.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v5.2d, #0
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v24.1d
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v24.2d
	ldr q29, [x21, #80]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #96]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	ext v3.16b, v3.16b, v3.16b, #8
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v3.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v4.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v5.16b, v5.16b, v5.16b, #8
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v4.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #192]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
23:
	b 21f
20:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	mov v6.d[0], x10
	ldr q29, [x21, #16]
	mov v6.d[1], x9
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	movi v3.2d, #0
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	movi v5.2d, #0
	ldr q29, [x21, #48]
	pmull v7.1q, v6.1d, v24.1d
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	pmull2 v7.1q, v6.2d, v24.2d
	aese v28.16b, v29.16b
	eor v3.16b, v3.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #80]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v16.2d
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v7.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v3.16b, v3.16b, v3.16b, #8
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v3.16b
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v4.1d, v1.1d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	eor v5.16b, v5.16b, v4.16b
	ldr q29, [x21, #144]
	ext v7.16b, v7.16b, v7.16b, #8
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #160]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
21:
	ret
	.p2align 6

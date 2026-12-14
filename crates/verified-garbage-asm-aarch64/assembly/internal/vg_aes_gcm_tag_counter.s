// The functions of `src/internal/vg_aes_gcm_tag_counter.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_tag_counter:
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 20f
	cbz x14, 22f
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #208]
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
	b 23f
22:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	ldr q29, [x21, #192]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
23:
	b 21f
20:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ldr q29, [x21, #160]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
21:
	ret
	.p2align 6

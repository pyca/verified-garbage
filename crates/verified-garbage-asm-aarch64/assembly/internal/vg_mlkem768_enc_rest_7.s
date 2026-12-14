// The functions of `src/internal/vg_mlkem768_enc_rest_7.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_enc_rest_7:
	str x30, [x27, #21768]
	str x24, [x27, #21776]
	str x19, [x27, #21784]
	add x19, x0, #0
	add x24, x1, #0
	movz x0, #17560, lsl #0
	add x0, x27, x0
	movz x1, #13464, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #13464, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #17728, lsl #0
	add x0, x27, x0
	movz x1, #14488, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #14488, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #17896, lsl #0
	add x0, x27, x0
	movz x1, #15512, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #15512, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #18064, lsl #0
	add x0, x27, x0
	movz x1, #29696, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #18232, lsl #0
	add x0, x27, x0
	movz x1, #30720, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #18400, lsl #0
	add x0, x27, x0
	movz x1, #31744, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #18568, lsl #0
	add x0, x27, x0
	movz x1, #16536, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x13, #4248, lsl #0
	add x13, x27, x13
	movz x14, #13464, lsl #0
	add x14, x27, x14
	movz x15, #17560, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot3_3072_1024}
	movz x0, #17560, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #17560, lsl #0
	add x0, x27, x0
	movz x1, #29696, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
20:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	add v2.8h, v0.8h, v1.8h
	cmhs v3.8h, v2.8h, v16.8h
	and v3.16b, v3.16b, v16.16b
	sub v2.8h, v2.8h, v3.8h
	str q2, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 20b
	movz x0, #17560, lsl #0
	add x0, x27, x0
	movz x1, #18584, lsl #0
	add x1, x27, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
21:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 21b
	movz x0, #18584, lsl #0
	add x0, x27, x0
	movz x1, #10, lsl #0
	add x2, x24, #0
	movz x3, #320, lsl #0
	bl {vg_mlkem_compress_encode}
	movz x13, #5272, lsl #0
	add x13, x27, x13
	movz x14, #13464, lsl #0
	add x14, x27, x14
	movz x15, #17560, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot3_3072_1024}
	movz x0, #17560, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #17560, lsl #0
	add x0, x27, x0
	movz x1, #30720, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
22:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	add v2.8h, v0.8h, v1.8h
	cmhs v3.8h, v2.8h, v16.8h
	and v3.16b, v3.16b, v16.16b
	sub v2.8h, v2.8h, v3.8h
	str q2, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 22b
	movz x0, #17560, lsl #0
	add x0, x27, x0
	movz x1, #18584, lsl #0
	add x1, x27, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
23:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 23b
	movz x0, #18584, lsl #0
	add x0, x27, x0
	movz x1, #10, lsl #0
	add x2, x24, #320
	movz x3, #320, lsl #0
	bl {vg_mlkem_compress_encode}
	movz x13, #6296, lsl #0
	add x13, x27, x13
	movz x14, #13464, lsl #0
	add x14, x27, x14
	movz x15, #17560, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot3_3072_1024}
	movz x0, #17560, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #17560, lsl #0
	add x0, x27, x0
	movz x1, #31744, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
24:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	add v2.8h, v0.8h, v1.8h
	cmhs v3.8h, v2.8h, v16.8h
	and v3.16b, v3.16b, v16.16b
	sub v2.8h, v2.8h, v3.8h
	str q2, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 24b
	movz x0, #17560, lsl #0
	add x0, x27, x0
	movz x1, #18584, lsl #0
	add x1, x27, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
25:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 25b
	movz x0, #18584, lsl #0
	add x0, x27, x0
	movz x1, #10, lsl #0
	add x2, x24, #640
	movz x3, #320, lsl #0
	bl {vg_mlkem_compress_encode}
	add x0, x19, #0
	movz x1, #4248, lsl #0
	add x1, x27, x1
	movz x9, #256, lsl #0
	movk x9, #65282, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #65285, lsl #48
	dup v16.2d, x9
	movz x9, #1798, lsl #0
	movk x9, #65288, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #65291, lsl #48
	mov v16.d[1], x9
	movz x9, #4095, lsl #0
	dup v17.4s, w9
	movz x9, #3329, lsl #0
	dup v18.4s, w9
	movz x11, #32, lsl #0
26:
	ldr x9, [x0, #0]
	ldr w10, [x0, #8]
	dup v0.2d, x9
	mov v0.d[1], x10
	tbl v1.16b, {v0.16b}, v16.16b
	and v2.16b, v1.16b, v17.16b
	ushr v3.4s, v1.4s, #12
	sub v4.4s, v2.4s, v18.4s
	umin v2.4s, v2.4s, v4.4s
	sub v4.4s, v3.4s, v18.4s
	umin v3.4s, v3.4s, v4.4s
	zip1 v0.4s, v2.4s, v3.4s
	zip2 v1.4s, v2.4s, v3.4s
	uzp1 v0.8h, v0.8h, v1.8h
	str q0, [x1, #0]
	add x0, x0, #12
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 26b
	add x0, x19, #384
	movz x1, #5272, lsl #0
	add x1, x27, x1
	movz x9, #256, lsl #0
	movk x9, #65282, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #65285, lsl #48
	dup v16.2d, x9
	movz x9, #1798, lsl #0
	movk x9, #65288, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #65291, lsl #48
	mov v16.d[1], x9
	movz x9, #4095, lsl #0
	dup v17.4s, w9
	movz x9, #3329, lsl #0
	dup v18.4s, w9
	movz x11, #32, lsl #0
27:
	ldr x9, [x0, #0]
	ldr w10, [x0, #8]
	dup v0.2d, x9
	mov v0.d[1], x10
	tbl v1.16b, {v0.16b}, v16.16b
	and v2.16b, v1.16b, v17.16b
	ushr v3.4s, v1.4s, #12
	sub v4.4s, v2.4s, v18.4s
	umin v2.4s, v2.4s, v4.4s
	sub v4.4s, v3.4s, v18.4s
	umin v3.4s, v3.4s, v4.4s
	zip1 v0.4s, v2.4s, v3.4s
	zip2 v1.4s, v2.4s, v3.4s
	uzp1 v0.8h, v0.8h, v1.8h
	str q0, [x1, #0]
	add x0, x0, #12
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 27b
	add x0, x19, #768
	movz x1, #6296, lsl #0
	add x1, x27, x1
	movz x9, #256, lsl #0
	movk x9, #65282, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #65285, lsl #48
	dup v16.2d, x9
	movz x9, #1798, lsl #0
	movk x9, #65288, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #65291, lsl #48
	mov v16.d[1], x9
	movz x9, #4095, lsl #0
	dup v17.4s, w9
	movz x9, #3329, lsl #0
	dup v18.4s, w9
	movz x11, #32, lsl #0
28:
	ldr x9, [x0, #0]
	ldr w10, [x0, #8]
	dup v0.2d, x9
	mov v0.d[1], x10
	tbl v1.16b, {v0.16b}, v16.16b
	and v2.16b, v1.16b, v17.16b
	ushr v3.4s, v1.4s, #12
	sub v4.4s, v2.4s, v18.4s
	umin v2.4s, v2.4s, v4.4s
	sub v4.4s, v3.4s, v18.4s
	umin v3.4s, v3.4s, v4.4s
	zip1 v0.4s, v2.4s, v3.4s
	zip2 v1.4s, v2.4s, v3.4s
	uzp1 v0.8h, v0.8h, v1.8h
	str q0, [x1, #0]
	add x0, x0, #12
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 28b
	movz x13, #4248, lsl #0
	add x13, x27, x13
	movz x14, #13464, lsl #0
	add x14, x27, x14
	movz x15, #17560, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot3_1024_1024}
	movz x0, #17560, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #17560, lsl #0
	add x0, x27, x0
	movz x1, #16536, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
29:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	add v2.8h, v0.8h, v1.8h
	cmhs v3.8h, v2.8h, v16.8h
	and v3.16b, v3.16b, v16.16b
	sub v2.8h, v2.8h, v3.8h
	str q2, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 29b
	movz x0, #17560, lsl #0
	add x0, x27, x0
	movz x1, #18584, lsl #0
	add x1, x27, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
210:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 210b
	add x0, x27, #912
	movz x1, #32, lsl #0
	movz x2, #1, lsl #0
	movz x3, #16536, lsl #0
	add x3, x27, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #18584, lsl #0
	add x0, x27, x0
	movz x1, #16536, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_add}
	movz x0, #18584, lsl #0
	add x0, x27, x0
	movz x1, #4, lsl #0
	add x2, x24, #960
	movz x3, #128, lsl #0
	bl {vg_mlkem_compress_encode}
	ldr x30, [x27, #21768]
	ldr x24, [x27, #21776]
	ldr x19, [x27, #21784]
	ret
	.p2align 6

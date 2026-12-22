// The functions of `src/internal/vg_mlkem1024_enc_rest_9.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_enc_rest_9:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x30, [x27, #30440]
	str x24, [x27, #30448]
	str x19, [x27, #30456]
	add x19, x0, #0
	add x24, x1, #0
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #20632, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #20632, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #25920, lsl #0
	add x0, x27, x0
	movz x1, #21656, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #21656, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #26088, lsl #0
	add x0, x27, x0
	movz x1, #22680, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #22680, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #26256, lsl #0
	add x0, x27, x0
	movz x1, #23704, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #23704, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #26424, lsl #0
	add x0, x27, x0
	movz x1, #45056, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #26592, lsl #0
	add x0, x27, x0
	movz x1, #46080, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #26760, lsl #0
	add x0, x27, x0
	movz x1, #47104, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #26928, lsl #0
	add x0, x27, x0
	movz x1, #48128, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #27096, lsl #0
	add x0, x27, x0
	movz x1, #24728, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x13, #4248, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_4096_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #45056, lsl #0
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
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #26776, lsl #0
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
	movz x0, #26776, lsl #0
	add x0, x27, x0
	movz x1, #11, lsl #0
	add x2, x24, #0
	movz x3, #352, lsl #0
	bl {vg_mlkem1024_compress_encode}
	movz x13, #5272, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_4096_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #46080, lsl #0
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
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #26776, lsl #0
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
	movz x0, #26776, lsl #0
	add x0, x27, x0
	movz x1, #11, lsl #0
	add x2, x24, #352
	movz x3, #352, lsl #0
	bl {vg_mlkem1024_compress_encode}
	movz x13, #6296, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_4096_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #47104, lsl #0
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
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #26776, lsl #0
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
	movz x0, #26776, lsl #0
	add x0, x27, x0
	movz x1, #11, lsl #0
	add x2, x24, #704
	movz x3, #352, lsl #0
	bl {vg_mlkem1024_compress_encode}
	movz x13, #7320, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_4096_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #48128, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
26:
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
	cbnz x11, 26b
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #26776, lsl #0
	add x1, x27, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
27:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 27b
	movz x0, #26776, lsl #0
	add x0, x27, x0
	movz x1, #11, lsl #0
	add x2, x24, #1056
	movz x3, #352, lsl #0
	bl {vg_mlkem1024_compress_encode}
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
29:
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
	cbnz x11, 29b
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
210:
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
	cbnz x11, 210b
	add x0, x19, #1152
	movz x1, #7320, lsl #0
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
211:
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
	cbnz x11, 211b
	movz x13, #4248, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_1024_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #24728, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
212:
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
	cbnz x11, 212b
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #26776, lsl #0
	add x1, x27, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
213:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 213b
	add x0, x27, #912
	movz x1, #32, lsl #0
	movz x2, #1, lsl #0
	movz x3, #24728, lsl #0
	add x3, x27, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #26776, lsl #0
	add x0, x27, x0
	movz x1, #24728, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_add}
	movz x0, #26776, lsl #0
	add x0, x27, x0
	movz x1, #5, lsl #0
	add x2, x24, #1408
	movz x3, #160, lsl #0
	bl {vg_mlkem1024_compress_encode}
	ldr x30, [x27, #30440]
	ldr x24, [x27, #30448]
	ldr x19, [x27, #30456]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

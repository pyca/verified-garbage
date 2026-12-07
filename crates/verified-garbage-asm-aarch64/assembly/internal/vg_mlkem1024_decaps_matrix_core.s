// The functions of `src/internal/vg_mlkem1024_decaps_matrix_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_decaps_matrix_core:
	ldr x9, [x0, #11360]
	cbz x9, 20f
	str x24, [x3, #30392]
	str x30, [x3, #30400]
	str x25, [x3, #30408]
	str x26, [x3, #30416]
	str x27, [x3, #30424]
	str x28, [x3, #30432]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x2, #0
	add x28, x3, #0
	movz x24, #1, lsl #0
	add x0, x26, #0
	movz x1, #352, lsl #0
	movz x2, #11, lsl #0
	movz x3, #26776, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #26776, lsl #0
	add x0, x28, x0
	movz x1, #20632, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
22:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 22b
	movz x0, #20632, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #352
	movz x1, #352, lsl #0
	movz x2, #11, lsl #0
	movz x3, #26776, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #26776, lsl #0
	add x0, x28, x0
	movz x1, #21656, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
23:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 23b
	movz x0, #21656, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #704
	movz x1, #352, lsl #0
	movz x2, #11, lsl #0
	movz x3, #26776, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #26776, lsl #0
	add x0, x28, x0
	movz x1, #22680, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
24:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 24b
	movz x0, #22680, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #1056
	movz x1, #352, lsl #0
	movz x2, #11, lsl #0
	movz x3, #26776, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #26776, lsl #0
	add x0, x28, x0
	movz x1, #23704, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
25:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 25b
	movz x0, #23704, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x25, #0
	movz x1, #4248, lsl #0
	add x1, x28, x1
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
	add x0, x25, #384
	movz x1, #5272, lsl #0
	add x1, x28, x1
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
	add x0, x25, #768
	movz x1, #6296, lsl #0
	add x1, x28, x1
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
	add x0, x25, #1152
	movz x1, #7320, lsl #0
	add x1, x28, x1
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
	movz x0, #25752, lsl #0
	add x0, x28, x0
	movz x9, #3329, lsl #0
	movz x10, #55259, lsl #0
	movk x10, #9, lsl #16
	dup v16.4s, w9
	dup v17.4s, w10
	adrp x3, {VG_MLKEM_GAMMA}
	add x3, x3, {VG_MLKEM_GAMMA}
	movz x11, #16, lsl #0
	movz x12, #0, lsl #0
210:
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movz x1, #4248, lsl #0
	add x1, x28, x1
	movz x2, #20632, lsl #0
	add x2, x28, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #5272, lsl #0
	add x1, x28, x1
	movz x2, #21656, lsl #0
	add x2, x28, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #6296, lsl #0
	add x1, x28, x1
	movz x2, #22680, lsl #0
	add x2, x28, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #7320, lsl #0
	add x1, x28, x1
	movz x2, #23704, lsl #0
	add x2, x28, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	ldr q18, [x3, #0]
	ldr q28, [x3, #16]
	sqdmulh v24.4s, v22.4s, v17.4s
	mls v22.4s, v24.4s, v16.4s
	mla v21.4s, v22.4s, v18.4s
	sqdmulh v24.4s, v21.4s, v17.4s
	mls v21.4s, v24.4s, v16.4s
	sub v24.4s, v21.4s, v16.4s
	umin v21.4s, v21.4s, v24.4s
	sqdmulh v24.4s, v23.4s, v17.4s
	mls v23.4s, v24.4s, v16.4s
	sub v24.4s, v23.4s, v16.4s
	umin v23.4s, v23.4s, v24.4s
	sqdmulh v24.4s, v26.4s, v17.4s
	mls v26.4s, v24.4s, v16.4s
	mla v25.4s, v26.4s, v28.4s
	sqdmulh v24.4s, v25.4s, v17.4s
	mls v25.4s, v24.4s, v16.4s
	sub v24.4s, v25.4s, v16.4s
	umin v25.4s, v25.4s, v24.4s
	sqdmulh v24.4s, v27.4s, v17.4s
	mls v27.4s, v24.4s, v16.4s
	sub v24.4s, v27.4s, v16.4s
	umin v27.4s, v27.4s, v24.4s
	uzp1 v0.8h, v21.8h, v25.8h
	uzp1 v1.8h, v23.8h, v27.8h
	zip1 v2.8h, v0.8h, v1.8h
	zip2 v3.8h, v0.8h, v1.8h
	str q2, [x0, #0]
	str q3, [x0, #16]
	add x0, x0, #32
	add x3, x3, #32
	add x12, x12, #32
	sub x11, x11, #1
	cbnz x11, 210b
	movz x0, #25752, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x28, x0
	movz x1, #26776, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
211:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 211b
	add x0, x26, #1408
	movz x1, #160, lsl #0
	movz x2, #5, lsl #0
	movz x3, #24728, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #24728, lsl #0
	add x0, x28, x0
	movz x1, #26776, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_sub}
	movz x0, #24728, lsl #0
	add x0, x28, x0
	movz x1, #1, lsl #0
	add x2, x28, #912
	movz x3, #32, lsl #0
	bl {vg_mlkem_compress_encode}
	add x0, x28, #0
	movz x9, #0, lsl #0
	stp x9, x9, [x0, #0]
	stp x9, x9, [x0, #16]
	stp x9, x9, [x0, #32]
	stp x9, x9, [x0, #48]
	stp x9, x9, [x0, #64]
	stp x9, x9, [x0, #80]
	stp x9, x9, [x0, #96]
	stp x9, x9, [x0, #112]
	stp x9, x9, [x0, #128]
	stp x9, x9, [x0, #144]
	stp x9, x9, [x0, #160]
	stp x9, x9, [x0, #176]
	str x9, [x0, #192]
	str x30, [x28, #800]
	add x2, x28, #912
	ldr x9, [x2, #0]
	ldr x10, [x28, #0]
	eor x9, x9, x10
	str x9, [x28, #0]
	add x2, x28, #920
	ldr x9, [x2, #0]
	ldr x10, [x28, #8]
	eor x9, x9, x10
	str x9, [x28, #8]
	add x2, x28, #928
	ldr x9, [x2, #0]
	ldr x10, [x28, #16]
	eor x9, x9, x10
	str x9, [x28, #16]
	add x2, x28, #936
	ldr x9, [x2, #0]
	ldr x10, [x28, #24]
	eor x9, x9, x10
	str x9, [x28, #24]
	add x2, x25, #3104
	ldr x9, [x2, #0]
	ldr x10, [x28, #32]
	eor x9, x9, x10
	str x9, [x28, #32]
	add x2, x25, #3112
	ldr x9, [x2, #0]
	ldr x10, [x28, #40]
	eor x9, x9, x10
	str x9, [x28, #40]
	add x2, x25, #3120
	ldr x9, [x2, #0]
	ldr x10, [x28, #48]
	eor x9, x9, x10
	str x9, [x28, #48]
	add x2, x25, #3128
	ldr x9, [x2, #0]
	ldr x10, [x28, #56]
	eor x9, x9, x10
	str x9, [x28, #56]
	ldrb w9, [x28, #64]
	movz x10, #6, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #64]
	ldrb w9, [x28, #71]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #71]
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x28, #0]
	add x2, x28, #984
	str x9, [x2, #0]
	ldr x9, [x28, #8]
	add x2, x28, #992
	str x9, [x2, #0]
	ldr x9, [x28, #16]
	add x2, x28, #1000
	str x9, [x2, #0]
	ldr x9, [x28, #24]
	add x2, x28, #1008
	str x9, [x2, #0]
	ldr x9, [x28, #32]
	add x2, x28, #944
	str x9, [x2, #0]
	ldr x9, [x28, #40]
	add x2, x28, #952
	str x9, [x2, #0]
	ldr x9, [x28, #48]
	add x2, x28, #960
	str x9, [x2, #0]
	ldr x9, [x28, #56]
	add x2, x28, #968
	str x9, [x2, #0]
	ldr x30, [x28, #800]
	ldr x9, [x25, #3072]
	str x9, [x28, #840]
	ldr x9, [x25, #3080]
	str x9, [x28, #848]
	ldr x9, [x25, #3088]
	str x9, [x28, #856]
	ldr x9, [x25, #3096]
	str x9, [x28, #864]
	add x0, x28, #0
	movz x9, #0, lsl #0
	stp x9, x9, [x0, #0]
	stp x9, x9, [x0, #16]
	stp x9, x9, [x0, #32]
	stp x9, x9, [x0, #48]
	stp x9, x9, [x0, #64]
	stp x9, x9, [x0, #80]
	stp x9, x9, [x0, #96]
	stp x9, x9, [x0, #112]
	stp x9, x9, [x0, #128]
	stp x9, x9, [x0, #144]
	stp x9, x9, [x0, #160]
	stp x9, x9, [x0, #176]
	str x9, [x0, #192]
	ldr x9, [x25, #3136]
	str x9, [x28, #28792]
	ldr x9, [x25, #3144]
	str x9, [x28, #28800]
	ldr x9, [x25, #3152]
	str x9, [x28, #28808]
	ldr x9, [x25, #3160]
	str x9, [x28, #28816]
	ldr x9, [x26, #0]
	str x9, [x28, #28824]
	ldr x9, [x26, #8]
	str x9, [x28, #28832]
	ldr x9, [x26, #16]
	str x9, [x28, #28840]
	ldr x9, [x26, #24]
	str x9, [x28, #28848]
	ldr x9, [x26, #32]
	str x9, [x28, #28856]
	ldr x9, [x26, #40]
	str x9, [x28, #28864]
	ldr x9, [x26, #48]
	str x9, [x28, #28872]
	ldr x9, [x26, #56]
	str x9, [x28, #28880]
	ldr x9, [x26, #64]
	str x9, [x28, #28888]
	ldr x9, [x26, #72]
	str x9, [x28, #28896]
	ldr x9, [x26, #80]
	str x9, [x28, #28904]
	ldr x9, [x26, #88]
	str x9, [x28, #28912]
	ldr x9, [x26, #96]
	str x9, [x28, #28920]
	ldr x9, [x26, #104]
	str x9, [x28, #28928]
	ldr x9, [x26, #112]
	str x9, [x28, #28936]
	ldr x9, [x26, #120]
	str x9, [x28, #28944]
	ldr x9, [x26, #128]
	str x9, [x28, #28952]
	ldr x9, [x26, #136]
	str x9, [x28, #28960]
	ldr x9, [x26, #144]
	str x9, [x28, #28968]
	ldr x9, [x26, #152]
	str x9, [x28, #28976]
	ldr x9, [x26, #160]
	str x9, [x28, #28984]
	ldr x9, [x26, #168]
	str x9, [x28, #28992]
	ldr x9, [x26, #176]
	str x9, [x28, #29000]
	ldr x9, [x26, #184]
	str x9, [x28, #29008]
	ldr x9, [x26, #192]
	str x9, [x28, #29016]
	ldr x9, [x26, #200]
	str x9, [x28, #29024]
	ldr x9, [x26, #208]
	str x9, [x28, #29032]
	ldr x9, [x26, #216]
	str x9, [x28, #29040]
	ldr x9, [x26, #224]
	str x9, [x28, #29048]
	ldr x9, [x26, #232]
	str x9, [x28, #29056]
	ldr x9, [x26, #240]
	str x9, [x28, #29064]
	ldr x9, [x26, #248]
	str x9, [x28, #29072]
	ldr x9, [x26, #256]
	str x9, [x28, #29080]
	ldr x9, [x26, #264]
	str x9, [x28, #29088]
	ldr x9, [x26, #272]
	str x9, [x28, #29096]
	ldr x9, [x26, #280]
	str x9, [x28, #29104]
	ldr x9, [x26, #288]
	str x9, [x28, #29112]
	ldr x9, [x26, #296]
	str x9, [x28, #29120]
	ldr x9, [x26, #304]
	str x9, [x28, #29128]
	ldr x9, [x26, #312]
	str x9, [x28, #29136]
	ldr x9, [x26, #320]
	str x9, [x28, #29144]
	ldr x9, [x26, #328]
	str x9, [x28, #29152]
	ldr x9, [x26, #336]
	str x9, [x28, #29160]
	ldr x9, [x26, #344]
	str x9, [x28, #29168]
	ldr x9, [x26, #352]
	str x9, [x28, #29176]
	ldr x9, [x26, #360]
	str x9, [x28, #29184]
	ldr x9, [x26, #368]
	str x9, [x28, #29192]
	ldr x9, [x26, #376]
	str x9, [x28, #29200]
	ldr x9, [x26, #384]
	str x9, [x28, #29208]
	ldr x9, [x26, #392]
	str x9, [x28, #29216]
	ldr x9, [x26, #400]
	str x9, [x28, #29224]
	ldr x9, [x26, #408]
	str x9, [x28, #29232]
	ldr x9, [x26, #416]
	str x9, [x28, #29240]
	ldr x9, [x26, #424]
	str x9, [x28, #29248]
	ldr x9, [x26, #432]
	str x9, [x28, #29256]
	ldr x9, [x26, #440]
	str x9, [x28, #29264]
	ldr x9, [x26, #448]
	str x9, [x28, #29272]
	ldr x9, [x26, #456]
	str x9, [x28, #29280]
	ldr x9, [x26, #464]
	str x9, [x28, #29288]
	ldr x9, [x26, #472]
	str x9, [x28, #29296]
	ldr x9, [x26, #480]
	str x9, [x28, #29304]
	ldr x9, [x26, #488]
	str x9, [x28, #29312]
	ldr x9, [x26, #496]
	str x9, [x28, #29320]
	ldr x9, [x26, #504]
	str x9, [x28, #29328]
	ldr x9, [x26, #512]
	str x9, [x28, #29336]
	ldr x9, [x26, #520]
	str x9, [x28, #29344]
	ldr x9, [x26, #528]
	str x9, [x28, #29352]
	ldr x9, [x26, #536]
	str x9, [x28, #29360]
	ldr x9, [x26, #544]
	str x9, [x28, #29368]
	ldr x9, [x26, #552]
	str x9, [x28, #29376]
	ldr x9, [x26, #560]
	str x9, [x28, #29384]
	ldr x9, [x26, #568]
	str x9, [x28, #29392]
	ldr x9, [x26, #576]
	str x9, [x28, #29400]
	ldr x9, [x26, #584]
	str x9, [x28, #29408]
	ldr x9, [x26, #592]
	str x9, [x28, #29416]
	ldr x9, [x26, #600]
	str x9, [x28, #29424]
	ldr x9, [x26, #608]
	str x9, [x28, #29432]
	ldr x9, [x26, #616]
	str x9, [x28, #29440]
	ldr x9, [x26, #624]
	str x9, [x28, #29448]
	ldr x9, [x26, #632]
	str x9, [x28, #29456]
	ldr x9, [x26, #640]
	str x9, [x28, #29464]
	ldr x9, [x26, #648]
	str x9, [x28, #29472]
	ldr x9, [x26, #656]
	str x9, [x28, #29480]
	ldr x9, [x26, #664]
	str x9, [x28, #29488]
	ldr x9, [x26, #672]
	str x9, [x28, #29496]
	ldr x9, [x26, #680]
	str x9, [x28, #29504]
	ldr x9, [x26, #688]
	str x9, [x28, #29512]
	ldr x9, [x26, #696]
	str x9, [x28, #29520]
	ldr x9, [x26, #704]
	str x9, [x28, #29528]
	ldr x9, [x26, #712]
	str x9, [x28, #29536]
	ldr x9, [x26, #720]
	str x9, [x28, #29544]
	ldr x9, [x26, #728]
	str x9, [x28, #29552]
	ldr x9, [x26, #736]
	str x9, [x28, #29560]
	ldr x9, [x26, #744]
	str x9, [x28, #29568]
	ldr x9, [x26, #752]
	str x9, [x28, #29576]
	ldr x9, [x26, #760]
	str x9, [x28, #29584]
	ldr x9, [x26, #768]
	str x9, [x28, #29592]
	ldr x9, [x26, #776]
	str x9, [x28, #29600]
	ldr x9, [x26, #784]
	str x9, [x28, #29608]
	ldr x9, [x26, #792]
	str x9, [x28, #29616]
	ldr x9, [x26, #800]
	str x9, [x28, #29624]
	ldr x9, [x26, #808]
	str x9, [x28, #29632]
	ldr x9, [x26, #816]
	str x9, [x28, #29640]
	ldr x9, [x26, #824]
	str x9, [x28, #29648]
	ldr x9, [x26, #832]
	str x9, [x28, #29656]
	ldr x9, [x26, #840]
	str x9, [x28, #29664]
	ldr x9, [x26, #848]
	str x9, [x28, #29672]
	ldr x9, [x26, #856]
	str x9, [x28, #29680]
	ldr x9, [x26, #864]
	str x9, [x28, #29688]
	ldr x9, [x26, #872]
	str x9, [x28, #29696]
	ldr x9, [x26, #880]
	str x9, [x28, #29704]
	ldr x9, [x26, #888]
	str x9, [x28, #29712]
	ldr x9, [x26, #896]
	str x9, [x28, #29720]
	ldr x9, [x26, #904]
	str x9, [x28, #29728]
	ldr x9, [x26, #912]
	str x9, [x28, #29736]
	ldr x9, [x26, #920]
	str x9, [x28, #29744]
	ldr x9, [x26, #928]
	str x9, [x28, #29752]
	ldr x9, [x26, #936]
	str x9, [x28, #29760]
	ldr x9, [x26, #944]
	str x9, [x28, #29768]
	ldr x9, [x26, #952]
	str x9, [x28, #29776]
	ldr x9, [x26, #960]
	str x9, [x28, #29784]
	ldr x9, [x26, #968]
	str x9, [x28, #29792]
	ldr x9, [x26, #976]
	str x9, [x28, #29800]
	ldr x9, [x26, #984]
	str x9, [x28, #29808]
	ldr x9, [x26, #992]
	str x9, [x28, #29816]
	ldr x9, [x26, #1000]
	str x9, [x28, #29824]
	ldr x9, [x26, #1008]
	str x9, [x28, #29832]
	ldr x9, [x26, #1016]
	str x9, [x28, #29840]
	ldr x9, [x26, #1024]
	str x9, [x28, #29848]
	ldr x9, [x26, #1032]
	str x9, [x28, #29856]
	ldr x9, [x26, #1040]
	str x9, [x28, #29864]
	ldr x9, [x26, #1048]
	str x9, [x28, #29872]
	ldr x9, [x26, #1056]
	str x9, [x28, #29880]
	ldr x9, [x26, #1064]
	str x9, [x28, #29888]
	ldr x9, [x26, #1072]
	str x9, [x28, #29896]
	ldr x9, [x26, #1080]
	str x9, [x28, #29904]
	ldr x9, [x26, #1088]
	str x9, [x28, #29912]
	ldr x9, [x26, #1096]
	str x9, [x28, #29920]
	ldr x9, [x26, #1104]
	str x9, [x28, #29928]
	ldr x9, [x26, #1112]
	str x9, [x28, #29936]
	ldr x9, [x26, #1120]
	str x9, [x28, #29944]
	ldr x9, [x26, #1128]
	str x9, [x28, #29952]
	ldr x9, [x26, #1136]
	str x9, [x28, #29960]
	ldr x9, [x26, #1144]
	str x9, [x28, #29968]
	ldr x9, [x26, #1152]
	str x9, [x28, #29976]
	ldr x9, [x26, #1160]
	str x9, [x28, #29984]
	ldr x9, [x26, #1168]
	str x9, [x28, #29992]
	ldr x9, [x26, #1176]
	str x9, [x28, #30000]
	ldr x9, [x26, #1184]
	str x9, [x28, #30008]
	ldr x9, [x26, #1192]
	str x9, [x28, #30016]
	ldr x9, [x26, #1200]
	str x9, [x28, #30024]
	ldr x9, [x26, #1208]
	str x9, [x28, #30032]
	ldr x9, [x26, #1216]
	str x9, [x28, #30040]
	ldr x9, [x26, #1224]
	str x9, [x28, #30048]
	ldr x9, [x26, #1232]
	str x9, [x28, #30056]
	ldr x9, [x26, #1240]
	str x9, [x28, #30064]
	ldr x9, [x26, #1248]
	str x9, [x28, #30072]
	ldr x9, [x26, #1256]
	str x9, [x28, #30080]
	ldr x9, [x26, #1264]
	str x9, [x28, #30088]
	ldr x9, [x26, #1272]
	str x9, [x28, #30096]
	ldr x9, [x26, #1280]
	str x9, [x28, #30104]
	ldr x9, [x26, #1288]
	str x9, [x28, #30112]
	ldr x9, [x26, #1296]
	str x9, [x28, #30120]
	ldr x9, [x26, #1304]
	str x9, [x28, #30128]
	ldr x9, [x26, #1312]
	str x9, [x28, #30136]
	ldr x9, [x26, #1320]
	str x9, [x28, #30144]
	ldr x9, [x26, #1328]
	str x9, [x28, #30152]
	ldr x9, [x26, #1336]
	str x9, [x28, #30160]
	ldr x9, [x26, #1344]
	str x9, [x28, #30168]
	ldr x9, [x26, #1352]
	str x9, [x28, #30176]
	ldr x9, [x26, #1360]
	str x9, [x28, #30184]
	ldr x9, [x26, #1368]
	str x9, [x28, #30192]
	ldr x9, [x26, #1376]
	str x9, [x28, #30200]
	ldr x9, [x26, #1384]
	str x9, [x28, #30208]
	ldr x9, [x26, #1392]
	str x9, [x28, #30216]
	ldr x9, [x26, #1400]
	str x9, [x28, #30224]
	ldr x9, [x26, #1408]
	str x9, [x28, #30232]
	ldr x9, [x26, #1416]
	str x9, [x28, #30240]
	ldr x9, [x26, #1424]
	str x9, [x28, #30248]
	ldr x9, [x26, #1432]
	str x9, [x28, #30256]
	ldr x9, [x26, #1440]
	str x9, [x28, #30264]
	ldr x9, [x26, #1448]
	str x9, [x28, #30272]
	ldr x9, [x26, #1456]
	str x9, [x28, #30280]
	ldr x9, [x26, #1464]
	str x9, [x28, #30288]
	ldr x9, [x26, #1472]
	str x9, [x28, #30296]
	ldr x9, [x26, #1480]
	str x9, [x28, #30304]
	ldr x9, [x26, #1488]
	str x9, [x28, #30312]
	ldr x9, [x26, #1496]
	str x9, [x28, #30320]
	ldr x9, [x26, #1504]
	str x9, [x28, #30328]
	ldr x9, [x26, #1512]
	str x9, [x28, #30336]
	ldr x9, [x26, #1520]
	str x9, [x28, #30344]
	ldr x9, [x26, #1528]
	str x9, [x28, #30352]
	ldr x9, [x26, #1536]
	str x9, [x28, #30360]
	ldr x9, [x26, #1544]
	str x9, [x28, #30368]
	ldr x9, [x26, #1552]
	str x9, [x28, #30376]
	ldr x9, [x26, #1560]
	str x9, [x28, #30384]
	add x0, x28, #1176
	add x1, x28, #944
	movz x2, #7936, lsl #0
	movz x3, #28792, lsl #0
	add x3, x28, x3
	movz x4, #25752, lsl #0
	add x4, x28, x4
	bl {vg_mlkem_jprf2}
	add x0, x28, #1176
	add x1, x28, #944
	movz x2, #7938, lsl #0
	movz x3, #28928, lsl #0
	add x3, x28, x3
	movz x4, #26088, lsl #0
	add x4, x28, x4
	bl {vg_mlkem_jprf2}
	add x0, x28, #1176
	add x1, x28, #944
	movz x2, #7940, lsl #0
	movz x3, #29064, lsl #0
	add x3, x28, x3
	movz x4, #26424, lsl #0
	add x4, x28, x4
	bl {vg_mlkem_jprf2}
	add x0, x28, #1176
	add x1, x28, #944
	movz x2, #7942, lsl #0
	movz x3, #29200, lsl #0
	add x3, x28, x3
	movz x4, #26760, lsl #0
	add x4, x28, x4
	bl {vg_mlkem_jprf2}
	add x0, x28, #1176
	add x1, x28, #944
	movz x2, #7944, lsl #0
	movz x3, #29336, lsl #0
	add x3, x28, x3
	movz x4, #27096, lsl #0
	add x4, x28, x4
	bl {vg_mlkem_jprf2}
	movz x1, #29472, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #29608, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #29744, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #29880, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #30016, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #30152, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x28, #30288]
	ldr x10, [x28, #0]
	eor x9, x9, x10
	str x9, [x28, #0]
	ldr x9, [x28, #30296]
	ldr x10, [x28, #8]
	eor x9, x9, x10
	str x9, [x28, #8]
	ldr x9, [x28, #30304]
	ldr x10, [x28, #16]
	eor x9, x9, x10
	str x9, [x28, #16]
	ldr x9, [x28, #30312]
	ldr x10, [x28, #24]
	eor x9, x9, x10
	str x9, [x28, #24]
	ldr x9, [x28, #30320]
	ldr x10, [x28, #32]
	eor x9, x9, x10
	str x9, [x28, #32]
	ldr x9, [x28, #30328]
	ldr x10, [x28, #40]
	eor x9, x9, x10
	str x9, [x28, #40]
	ldr x9, [x28, #30336]
	ldr x10, [x28, #48]
	eor x9, x9, x10
	str x9, [x28, #48]
	ldr x9, [x28, #30344]
	ldr x10, [x28, #56]
	eor x9, x9, x10
	str x9, [x28, #56]
	ldr x9, [x28, #30352]
	ldr x10, [x28, #64]
	eor x9, x9, x10
	str x9, [x28, #64]
	ldr x9, [x28, #30360]
	ldr x10, [x28, #72]
	eor x9, x9, x10
	str x9, [x28, #72]
	ldr x9, [x28, #30368]
	ldr x10, [x28, #80]
	eor x9, x9, x10
	str x9, [x28, #80]
	ldr x9, [x28, #30376]
	ldr x10, [x28, #88]
	eor x9, x9, x10
	str x9, [x28, #88]
	ldr x9, [x28, #30384]
	ldr x10, [x28, #96]
	eor x9, x9, x10
	str x9, [x28, #96]
	ldrb w9, [x28, #104]
	movz x10, #31, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #104]
	ldrb w9, [x28, #135]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #135]
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x28, #0]
	str x9, [x28, #1016]
	ldr x9, [x28, #8]
	str x9, [x28, #1024]
	ldr x9, [x28, #16]
	str x9, [x28, #1032]
	ldr x9, [x28, #24]
	str x9, [x28, #1040]
	add x0, x25, #1536
	movz x1, #28824, lsl #0
	add x1, x28, x1
	bl {vg_mlkem1024_enc_rest_dk_9}
	add x0, x26, #0
	movz x1, #28824, lsl #0
	add x1, x28, x1
	movz x2, #196, lsl #0
	movz x10, #0, lsl #0
212:
	ldr x9, [x0, #0]
	ldr x11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #8
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 212b
	movz x11, #0, lsl #0
	sub x11, x11, x10
	orr x10, x10, x11
	lsr x10, x10, #63
	sub x10, x10, #1
	ldr x12, [x28, #984]
	ldr x13, [x28, #1016]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x27, #0]
	ldr x12, [x28, #992]
	ldr x13, [x28, #1024]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x27, #8]
	ldr x12, [x28, #1000]
	ldr x13, [x28, #1032]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x27, #16]
	ldr x12, [x28, #1008]
	ldr x13, [x28, #1040]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x27, #24]
	add x0, x24, #0
	ldr x24, [x28, #30392]
	ldr x30, [x28, #30400]
	ldr x25, [x28, #30408]
	ldr x26, [x28, #30416]
	ldr x27, [x28, #30424]
	ldr x28, [x28, #30432]
21:
	ret
20:
	str x24, [x3, #30392]
	str x30, [x3, #30400]
	str x25, [x3, #30408]
	str x26, [x3, #30416]
	str x27, [x3, #30424]
	str x28, [x3, #30432]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x2, #0
	add x28, x3, #0
	movz x24, #1, lsl #0
	add x0, x26, #0
	movz x1, #352, lsl #0
	movz x2, #11, lsl #0
	movz x3, #26776, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #26776, lsl #0
	add x0, x28, x0
	movz x1, #20632, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
213:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 213b
	movz x0, #20632, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #352
	movz x1, #352, lsl #0
	movz x2, #11, lsl #0
	movz x3, #26776, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #26776, lsl #0
	add x0, x28, x0
	movz x1, #21656, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
214:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 214b
	movz x0, #21656, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #704
	movz x1, #352, lsl #0
	movz x2, #11, lsl #0
	movz x3, #26776, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #26776, lsl #0
	add x0, x28, x0
	movz x1, #22680, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
215:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 215b
	movz x0, #22680, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #1056
	movz x1, #352, lsl #0
	movz x2, #11, lsl #0
	movz x3, #26776, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #26776, lsl #0
	add x0, x28, x0
	movz x1, #23704, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
216:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 216b
	movz x0, #23704, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x25, #0
	movz x1, #4248, lsl #0
	add x1, x28, x1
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
217:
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
	cbnz x11, 217b
	add x0, x25, #384
	movz x1, #5272, lsl #0
	add x1, x28, x1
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
218:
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
	cbnz x11, 218b
	add x0, x25, #768
	movz x1, #6296, lsl #0
	add x1, x28, x1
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
219:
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
	cbnz x11, 219b
	add x0, x25, #1152
	movz x1, #7320, lsl #0
	add x1, x28, x1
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
220:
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
	cbnz x11, 220b
	movz x0, #25752, lsl #0
	add x0, x28, x0
	movz x9, #3329, lsl #0
	movz x10, #55259, lsl #0
	movk x10, #9, lsl #16
	dup v16.4s, w9
	dup v17.4s, w10
	adrp x3, {VG_MLKEM_GAMMA}
	add x3, x3, {VG_MLKEM_GAMMA}
	movz x11, #16, lsl #0
	movz x12, #0, lsl #0
221:
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movz x1, #4248, lsl #0
	add x1, x28, x1
	movz x2, #20632, lsl #0
	add x2, x28, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #5272, lsl #0
	add x1, x28, x1
	movz x2, #21656, lsl #0
	add x2, x28, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #6296, lsl #0
	add x1, x28, x1
	movz x2, #22680, lsl #0
	add x2, x28, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #7320, lsl #0
	add x1, x28, x1
	movz x2, #23704, lsl #0
	add x2, x28, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	ldr q18, [x3, #0]
	ldr q28, [x3, #16]
	sqdmulh v24.4s, v22.4s, v17.4s
	mls v22.4s, v24.4s, v16.4s
	mla v21.4s, v22.4s, v18.4s
	sqdmulh v24.4s, v21.4s, v17.4s
	mls v21.4s, v24.4s, v16.4s
	sub v24.4s, v21.4s, v16.4s
	umin v21.4s, v21.4s, v24.4s
	sqdmulh v24.4s, v23.4s, v17.4s
	mls v23.4s, v24.4s, v16.4s
	sub v24.4s, v23.4s, v16.4s
	umin v23.4s, v23.4s, v24.4s
	sqdmulh v24.4s, v26.4s, v17.4s
	mls v26.4s, v24.4s, v16.4s
	mla v25.4s, v26.4s, v28.4s
	sqdmulh v24.4s, v25.4s, v17.4s
	mls v25.4s, v24.4s, v16.4s
	sub v24.4s, v25.4s, v16.4s
	umin v25.4s, v25.4s, v24.4s
	sqdmulh v24.4s, v27.4s, v17.4s
	mls v27.4s, v24.4s, v16.4s
	sub v24.4s, v27.4s, v16.4s
	umin v27.4s, v27.4s, v24.4s
	uzp1 v0.8h, v21.8h, v25.8h
	uzp1 v1.8h, v23.8h, v27.8h
	zip1 v2.8h, v0.8h, v1.8h
	zip2 v3.8h, v0.8h, v1.8h
	str q2, [x0, #0]
	str q3, [x0, #16]
	add x0, x0, #32
	add x3, x3, #32
	add x12, x12, #32
	sub x11, x11, #1
	cbnz x11, 221b
	movz x0, #25752, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x28, x0
	movz x1, #26776, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
222:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 222b
	add x0, x26, #1408
	movz x1, #160, lsl #0
	movz x2, #5, lsl #0
	movz x3, #24728, lsl #0
	add x3, x28, x3
	bl {vg_mlkem1024_decode_decompress}
	movz x0, #24728, lsl #0
	add x0, x28, x0
	movz x1, #26776, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_sub}
	movz x0, #24728, lsl #0
	add x0, x28, x0
	movz x1, #1, lsl #0
	add x2, x28, #912
	movz x3, #32, lsl #0
	bl {vg_mlkem_compress_encode}
	add x0, x28, #0
	movz x9, #0, lsl #0
	stp x9, x9, [x0, #0]
	stp x9, x9, [x0, #16]
	stp x9, x9, [x0, #32]
	stp x9, x9, [x0, #48]
	stp x9, x9, [x0, #64]
	stp x9, x9, [x0, #80]
	stp x9, x9, [x0, #96]
	stp x9, x9, [x0, #112]
	stp x9, x9, [x0, #128]
	stp x9, x9, [x0, #144]
	stp x9, x9, [x0, #160]
	stp x9, x9, [x0, #176]
	str x9, [x0, #192]
	str x30, [x28, #800]
	add x2, x28, #912
	ldr x9, [x2, #0]
	ldr x10, [x28, #0]
	eor x9, x9, x10
	str x9, [x28, #0]
	add x2, x28, #920
	ldr x9, [x2, #0]
	ldr x10, [x28, #8]
	eor x9, x9, x10
	str x9, [x28, #8]
	add x2, x28, #928
	ldr x9, [x2, #0]
	ldr x10, [x28, #16]
	eor x9, x9, x10
	str x9, [x28, #16]
	add x2, x28, #936
	ldr x9, [x2, #0]
	ldr x10, [x28, #24]
	eor x9, x9, x10
	str x9, [x28, #24]
	add x2, x25, #3104
	ldr x9, [x2, #0]
	ldr x10, [x28, #32]
	eor x9, x9, x10
	str x9, [x28, #32]
	add x2, x25, #3112
	ldr x9, [x2, #0]
	ldr x10, [x28, #40]
	eor x9, x9, x10
	str x9, [x28, #40]
	add x2, x25, #3120
	ldr x9, [x2, #0]
	ldr x10, [x28, #48]
	eor x9, x9, x10
	str x9, [x28, #48]
	add x2, x25, #3128
	ldr x9, [x2, #0]
	ldr x10, [x28, #56]
	eor x9, x9, x10
	str x9, [x28, #56]
	ldrb w9, [x28, #64]
	movz x10, #6, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #64]
	ldrb w9, [x28, #71]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #71]
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x28, #0]
	add x2, x28, #984
	str x9, [x2, #0]
	ldr x9, [x28, #8]
	add x2, x28, #992
	str x9, [x2, #0]
	ldr x9, [x28, #16]
	add x2, x28, #1000
	str x9, [x2, #0]
	ldr x9, [x28, #24]
	add x2, x28, #1008
	str x9, [x2, #0]
	ldr x9, [x28, #32]
	add x2, x28, #944
	str x9, [x2, #0]
	ldr x9, [x28, #40]
	add x2, x28, #952
	str x9, [x2, #0]
	ldr x9, [x28, #48]
	add x2, x28, #960
	str x9, [x2, #0]
	ldr x9, [x28, #56]
	add x2, x28, #968
	str x9, [x2, #0]
	ldr x30, [x28, #800]
	ldr x9, [x25, #3072]
	str x9, [x28, #840]
	ldr x9, [x25, #3080]
	str x9, [x28, #848]
	ldr x9, [x25, #3088]
	str x9, [x28, #856]
	ldr x9, [x25, #3096]
	str x9, [x28, #864]
	add x0, x28, #0
	movz x9, #0, lsl #0
	stp x9, x9, [x0, #0]
	stp x9, x9, [x0, #16]
	stp x9, x9, [x0, #32]
	stp x9, x9, [x0, #48]
	stp x9, x9, [x0, #64]
	stp x9, x9, [x0, #80]
	stp x9, x9, [x0, #96]
	stp x9, x9, [x0, #112]
	stp x9, x9, [x0, #128]
	stp x9, x9, [x0, #144]
	stp x9, x9, [x0, #160]
	stp x9, x9, [x0, #176]
	str x9, [x0, #192]
	ldr x9, [x25, #3136]
	str x9, [x28, #28792]
	ldr x9, [x25, #3144]
	str x9, [x28, #28800]
	ldr x9, [x25, #3152]
	str x9, [x28, #28808]
	ldr x9, [x25, #3160]
	str x9, [x28, #28816]
	ldr x9, [x26, #0]
	str x9, [x28, #28824]
	ldr x9, [x26, #8]
	str x9, [x28, #28832]
	ldr x9, [x26, #16]
	str x9, [x28, #28840]
	ldr x9, [x26, #24]
	str x9, [x28, #28848]
	ldr x9, [x26, #32]
	str x9, [x28, #28856]
	ldr x9, [x26, #40]
	str x9, [x28, #28864]
	ldr x9, [x26, #48]
	str x9, [x28, #28872]
	ldr x9, [x26, #56]
	str x9, [x28, #28880]
	ldr x9, [x26, #64]
	str x9, [x28, #28888]
	ldr x9, [x26, #72]
	str x9, [x28, #28896]
	ldr x9, [x26, #80]
	str x9, [x28, #28904]
	ldr x9, [x26, #88]
	str x9, [x28, #28912]
	ldr x9, [x26, #96]
	str x9, [x28, #28920]
	ldr x9, [x26, #104]
	str x9, [x28, #28928]
	ldr x9, [x26, #112]
	str x9, [x28, #28936]
	ldr x9, [x26, #120]
	str x9, [x28, #28944]
	ldr x9, [x26, #128]
	str x9, [x28, #28952]
	ldr x9, [x26, #136]
	str x9, [x28, #28960]
	ldr x9, [x26, #144]
	str x9, [x28, #28968]
	ldr x9, [x26, #152]
	str x9, [x28, #28976]
	ldr x9, [x26, #160]
	str x9, [x28, #28984]
	ldr x9, [x26, #168]
	str x9, [x28, #28992]
	ldr x9, [x26, #176]
	str x9, [x28, #29000]
	ldr x9, [x26, #184]
	str x9, [x28, #29008]
	ldr x9, [x26, #192]
	str x9, [x28, #29016]
	ldr x9, [x26, #200]
	str x9, [x28, #29024]
	ldr x9, [x26, #208]
	str x9, [x28, #29032]
	ldr x9, [x26, #216]
	str x9, [x28, #29040]
	ldr x9, [x26, #224]
	str x9, [x28, #29048]
	ldr x9, [x26, #232]
	str x9, [x28, #29056]
	ldr x9, [x26, #240]
	str x9, [x28, #29064]
	ldr x9, [x26, #248]
	str x9, [x28, #29072]
	ldr x9, [x26, #256]
	str x9, [x28, #29080]
	ldr x9, [x26, #264]
	str x9, [x28, #29088]
	ldr x9, [x26, #272]
	str x9, [x28, #29096]
	ldr x9, [x26, #280]
	str x9, [x28, #29104]
	ldr x9, [x26, #288]
	str x9, [x28, #29112]
	ldr x9, [x26, #296]
	str x9, [x28, #29120]
	ldr x9, [x26, #304]
	str x9, [x28, #29128]
	ldr x9, [x26, #312]
	str x9, [x28, #29136]
	ldr x9, [x26, #320]
	str x9, [x28, #29144]
	ldr x9, [x26, #328]
	str x9, [x28, #29152]
	ldr x9, [x26, #336]
	str x9, [x28, #29160]
	ldr x9, [x26, #344]
	str x9, [x28, #29168]
	ldr x9, [x26, #352]
	str x9, [x28, #29176]
	ldr x9, [x26, #360]
	str x9, [x28, #29184]
	ldr x9, [x26, #368]
	str x9, [x28, #29192]
	ldr x9, [x26, #376]
	str x9, [x28, #29200]
	ldr x9, [x26, #384]
	str x9, [x28, #29208]
	ldr x9, [x26, #392]
	str x9, [x28, #29216]
	ldr x9, [x26, #400]
	str x9, [x28, #29224]
	ldr x9, [x26, #408]
	str x9, [x28, #29232]
	ldr x9, [x26, #416]
	str x9, [x28, #29240]
	ldr x9, [x26, #424]
	str x9, [x28, #29248]
	ldr x9, [x26, #432]
	str x9, [x28, #29256]
	ldr x9, [x26, #440]
	str x9, [x28, #29264]
	ldr x9, [x26, #448]
	str x9, [x28, #29272]
	ldr x9, [x26, #456]
	str x9, [x28, #29280]
	ldr x9, [x26, #464]
	str x9, [x28, #29288]
	ldr x9, [x26, #472]
	str x9, [x28, #29296]
	ldr x9, [x26, #480]
	str x9, [x28, #29304]
	ldr x9, [x26, #488]
	str x9, [x28, #29312]
	ldr x9, [x26, #496]
	str x9, [x28, #29320]
	ldr x9, [x26, #504]
	str x9, [x28, #29328]
	ldr x9, [x26, #512]
	str x9, [x28, #29336]
	ldr x9, [x26, #520]
	str x9, [x28, #29344]
	ldr x9, [x26, #528]
	str x9, [x28, #29352]
	ldr x9, [x26, #536]
	str x9, [x28, #29360]
	ldr x9, [x26, #544]
	str x9, [x28, #29368]
	ldr x9, [x26, #552]
	str x9, [x28, #29376]
	ldr x9, [x26, #560]
	str x9, [x28, #29384]
	ldr x9, [x26, #568]
	str x9, [x28, #29392]
	ldr x9, [x26, #576]
	str x9, [x28, #29400]
	ldr x9, [x26, #584]
	str x9, [x28, #29408]
	ldr x9, [x26, #592]
	str x9, [x28, #29416]
	ldr x9, [x26, #600]
	str x9, [x28, #29424]
	ldr x9, [x26, #608]
	str x9, [x28, #29432]
	ldr x9, [x26, #616]
	str x9, [x28, #29440]
	ldr x9, [x26, #624]
	str x9, [x28, #29448]
	ldr x9, [x26, #632]
	str x9, [x28, #29456]
	ldr x9, [x26, #640]
	str x9, [x28, #29464]
	ldr x9, [x26, #648]
	str x9, [x28, #29472]
	ldr x9, [x26, #656]
	str x9, [x28, #29480]
	ldr x9, [x26, #664]
	str x9, [x28, #29488]
	ldr x9, [x26, #672]
	str x9, [x28, #29496]
	ldr x9, [x26, #680]
	str x9, [x28, #29504]
	ldr x9, [x26, #688]
	str x9, [x28, #29512]
	ldr x9, [x26, #696]
	str x9, [x28, #29520]
	ldr x9, [x26, #704]
	str x9, [x28, #29528]
	ldr x9, [x26, #712]
	str x9, [x28, #29536]
	ldr x9, [x26, #720]
	str x9, [x28, #29544]
	ldr x9, [x26, #728]
	str x9, [x28, #29552]
	ldr x9, [x26, #736]
	str x9, [x28, #29560]
	ldr x9, [x26, #744]
	str x9, [x28, #29568]
	ldr x9, [x26, #752]
	str x9, [x28, #29576]
	ldr x9, [x26, #760]
	str x9, [x28, #29584]
	ldr x9, [x26, #768]
	str x9, [x28, #29592]
	ldr x9, [x26, #776]
	str x9, [x28, #29600]
	ldr x9, [x26, #784]
	str x9, [x28, #29608]
	ldr x9, [x26, #792]
	str x9, [x28, #29616]
	ldr x9, [x26, #800]
	str x9, [x28, #29624]
	ldr x9, [x26, #808]
	str x9, [x28, #29632]
	ldr x9, [x26, #816]
	str x9, [x28, #29640]
	ldr x9, [x26, #824]
	str x9, [x28, #29648]
	ldr x9, [x26, #832]
	str x9, [x28, #29656]
	ldr x9, [x26, #840]
	str x9, [x28, #29664]
	ldr x9, [x26, #848]
	str x9, [x28, #29672]
	ldr x9, [x26, #856]
	str x9, [x28, #29680]
	ldr x9, [x26, #864]
	str x9, [x28, #29688]
	ldr x9, [x26, #872]
	str x9, [x28, #29696]
	ldr x9, [x26, #880]
	str x9, [x28, #29704]
	ldr x9, [x26, #888]
	str x9, [x28, #29712]
	ldr x9, [x26, #896]
	str x9, [x28, #29720]
	ldr x9, [x26, #904]
	str x9, [x28, #29728]
	ldr x9, [x26, #912]
	str x9, [x28, #29736]
	ldr x9, [x26, #920]
	str x9, [x28, #29744]
	ldr x9, [x26, #928]
	str x9, [x28, #29752]
	ldr x9, [x26, #936]
	str x9, [x28, #29760]
	ldr x9, [x26, #944]
	str x9, [x28, #29768]
	ldr x9, [x26, #952]
	str x9, [x28, #29776]
	ldr x9, [x26, #960]
	str x9, [x28, #29784]
	ldr x9, [x26, #968]
	str x9, [x28, #29792]
	ldr x9, [x26, #976]
	str x9, [x28, #29800]
	ldr x9, [x26, #984]
	str x9, [x28, #29808]
	ldr x9, [x26, #992]
	str x9, [x28, #29816]
	ldr x9, [x26, #1000]
	str x9, [x28, #29824]
	ldr x9, [x26, #1008]
	str x9, [x28, #29832]
	ldr x9, [x26, #1016]
	str x9, [x28, #29840]
	ldr x9, [x26, #1024]
	str x9, [x28, #29848]
	ldr x9, [x26, #1032]
	str x9, [x28, #29856]
	ldr x9, [x26, #1040]
	str x9, [x28, #29864]
	ldr x9, [x26, #1048]
	str x9, [x28, #29872]
	ldr x9, [x26, #1056]
	str x9, [x28, #29880]
	ldr x9, [x26, #1064]
	str x9, [x28, #29888]
	ldr x9, [x26, #1072]
	str x9, [x28, #29896]
	ldr x9, [x26, #1080]
	str x9, [x28, #29904]
	ldr x9, [x26, #1088]
	str x9, [x28, #29912]
	ldr x9, [x26, #1096]
	str x9, [x28, #29920]
	ldr x9, [x26, #1104]
	str x9, [x28, #29928]
	ldr x9, [x26, #1112]
	str x9, [x28, #29936]
	ldr x9, [x26, #1120]
	str x9, [x28, #29944]
	ldr x9, [x26, #1128]
	str x9, [x28, #29952]
	ldr x9, [x26, #1136]
	str x9, [x28, #29960]
	ldr x9, [x26, #1144]
	str x9, [x28, #29968]
	ldr x9, [x26, #1152]
	str x9, [x28, #29976]
	ldr x9, [x26, #1160]
	str x9, [x28, #29984]
	ldr x9, [x26, #1168]
	str x9, [x28, #29992]
	ldr x9, [x26, #1176]
	str x9, [x28, #30000]
	ldr x9, [x26, #1184]
	str x9, [x28, #30008]
	ldr x9, [x26, #1192]
	str x9, [x28, #30016]
	ldr x9, [x26, #1200]
	str x9, [x28, #30024]
	ldr x9, [x26, #1208]
	str x9, [x28, #30032]
	ldr x9, [x26, #1216]
	str x9, [x28, #30040]
	ldr x9, [x26, #1224]
	str x9, [x28, #30048]
	ldr x9, [x26, #1232]
	str x9, [x28, #30056]
	ldr x9, [x26, #1240]
	str x9, [x28, #30064]
	ldr x9, [x26, #1248]
	str x9, [x28, #30072]
	ldr x9, [x26, #1256]
	str x9, [x28, #30080]
	ldr x9, [x26, #1264]
	str x9, [x28, #30088]
	ldr x9, [x26, #1272]
	str x9, [x28, #30096]
	ldr x9, [x26, #1280]
	str x9, [x28, #30104]
	ldr x9, [x26, #1288]
	str x9, [x28, #30112]
	ldr x9, [x26, #1296]
	str x9, [x28, #30120]
	ldr x9, [x26, #1304]
	str x9, [x28, #30128]
	ldr x9, [x26, #1312]
	str x9, [x28, #30136]
	ldr x9, [x26, #1320]
	str x9, [x28, #30144]
	ldr x9, [x26, #1328]
	str x9, [x28, #30152]
	ldr x9, [x26, #1336]
	str x9, [x28, #30160]
	ldr x9, [x26, #1344]
	str x9, [x28, #30168]
	ldr x9, [x26, #1352]
	str x9, [x28, #30176]
	ldr x9, [x26, #1360]
	str x9, [x28, #30184]
	ldr x9, [x26, #1368]
	str x9, [x28, #30192]
	ldr x9, [x26, #1376]
	str x9, [x28, #30200]
	ldr x9, [x26, #1384]
	str x9, [x28, #30208]
	ldr x9, [x26, #1392]
	str x9, [x28, #30216]
	ldr x9, [x26, #1400]
	str x9, [x28, #30224]
	ldr x9, [x26, #1408]
	str x9, [x28, #30232]
	ldr x9, [x26, #1416]
	str x9, [x28, #30240]
	ldr x9, [x26, #1424]
	str x9, [x28, #30248]
	ldr x9, [x26, #1432]
	str x9, [x28, #30256]
	ldr x9, [x26, #1440]
	str x9, [x28, #30264]
	ldr x9, [x26, #1448]
	str x9, [x28, #30272]
	ldr x9, [x26, #1456]
	str x9, [x28, #30280]
	ldr x9, [x26, #1464]
	str x9, [x28, #30288]
	ldr x9, [x26, #1472]
	str x9, [x28, #30296]
	ldr x9, [x26, #1480]
	str x9, [x28, #30304]
	ldr x9, [x26, #1488]
	str x9, [x28, #30312]
	ldr x9, [x26, #1496]
	str x9, [x28, #30320]
	ldr x9, [x26, #1504]
	str x9, [x28, #30328]
	ldr x9, [x26, #1512]
	str x9, [x28, #30336]
	ldr x9, [x26, #1520]
	str x9, [x28, #30344]
	ldr x9, [x26, #1528]
	str x9, [x28, #30352]
	ldr x9, [x26, #1536]
	str x9, [x28, #30360]
	ldr x9, [x26, #1544]
	str x9, [x28, #30368]
	ldr x9, [x26, #1552]
	str x9, [x28, #30376]
	ldr x9, [x26, #1560]
	str x9, [x28, #30384]
	add x2, x28, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x28, #840
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	movz x1, #28792, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x1, #28928, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x1, #29064, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #4248, lsl #0
	add x21, x28, x21
	movz x23, #5272, lsl #0
	add x23, x28, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 223f
	b 224f
223:
	bl {vg_mlkem_extra_pair_w16}
224:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x28, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x28, #840
	movz x9, #2, lsl #0
	movz x10, #3, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	movz x1, #29200, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x1, #29336, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x1, #29472, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #6296, lsl #0
	add x21, x28, x21
	movz x23, #7320, lsl #0
	add x23, x28, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 225f
	b 226f
225:
	bl {vg_mlkem_extra_pair_w16}
226:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x28, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x28, #840
	movz x9, #256, lsl #0
	movz x10, #257, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	movz x1, #29608, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x1, #29744, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x1, #29880, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #8344, lsl #0
	add x21, x28, x21
	movz x23, #9368, lsl #0
	add x23, x28, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 227f
	b 228f
227:
	bl {vg_mlkem_extra_pair_w16}
228:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x28, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x28, #840
	movz x9, #258, lsl #0
	movz x10, #259, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	movz x1, #30016, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x1, #30152, lsl #0
	add x1, x28, x1
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	ldr x9, [x28, #30288]
	ldr x10, [x28, #0]
	eor x9, x9, x10
	str x9, [x28, #0]
	ldr x9, [x28, #30296]
	ldr x10, [x28, #8]
	eor x9, x9, x10
	str x9, [x28, #8]
	ldr x9, [x28, #30304]
	ldr x10, [x28, #16]
	eor x9, x9, x10
	str x9, [x28, #16]
	ldr x9, [x28, #30312]
	ldr x10, [x28, #24]
	eor x9, x9, x10
	str x9, [x28, #24]
	ldr x9, [x28, #30320]
	ldr x10, [x28, #32]
	eor x9, x9, x10
	str x9, [x28, #32]
	ldr x9, [x28, #30328]
	ldr x10, [x28, #40]
	eor x9, x9, x10
	str x9, [x28, #40]
	ldr x9, [x28, #30336]
	ldr x10, [x28, #48]
	eor x9, x9, x10
	str x9, [x28, #48]
	ldr x9, [x28, #30344]
	ldr x10, [x28, #56]
	eor x9, x9, x10
	str x9, [x28, #56]
	ldr x9, [x28, #30352]
	ldr x10, [x28, #64]
	eor x9, x9, x10
	str x9, [x28, #64]
	ldr x9, [x28, #30360]
	ldr x10, [x28, #72]
	eor x9, x9, x10
	str x9, [x28, #72]
	ldr x9, [x28, #30368]
	ldr x10, [x28, #80]
	eor x9, x9, x10
	str x9, [x28, #80]
	ldr x9, [x28, #30376]
	ldr x10, [x28, #88]
	eor x9, x9, x10
	str x9, [x28, #88]
	ldr x9, [x28, #30384]
	ldr x10, [x28, #96]
	eor x9, x9, x10
	str x9, [x28, #96]
	ldrb w9, [x28, #104]
	movz x10, #31, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #104]
	ldrb w9, [x28, #135]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #135]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x28, #0
	ldr x16, [sp, #8]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #10392, lsl #0
	add x21, x28, x21
	movz x23, #11416, lsl #0
	add x23, x28, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 229f
	b 230f
229:
	bl {vg_mlkem_extra_pair_w16}
230:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	ldr x9, [x28, #0]
	str x9, [x28, #1016]
	ldr x9, [x28, #8]
	str x9, [x28, #1024]
	ldr x9, [x28, #16]
	str x9, [x28, #1032]
	ldr x9, [x28, #24]
	str x9, [x28, #1040]
	bl {vg_mlkem1024_pair_prf_840_1176_4248_944_25752_8_0_3}
	bl {vg_mlkem1024_pair_prf_840_1176_4248_944_25752_10_3_3}
	bl {vg_mlkem1024_pair_prf_840_1176_4248_944_25752_12_6_3}
	bl {vg_mlkem1024_pair_14}
	add x0, x25, #1536
	movz x1, #28824, lsl #0
	add x1, x28, x1
	bl {vg_mlkem1024_enc_rest_9}
	add x0, x26, #0
	movz x1, #28824, lsl #0
	add x1, x28, x1
	movz x2, #196, lsl #0
	movz x10, #0, lsl #0
231:
	ldr x9, [x0, #0]
	ldr x11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #8
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 231b
	movz x11, #0, lsl #0
	sub x11, x11, x10
	orr x10, x10, x11
	lsr x10, x10, #63
	sub x10, x10, #1
	ldr x12, [x28, #984]
	ldr x13, [x28, #1016]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x27, #0]
	ldr x12, [x28, #992]
	ldr x13, [x28, #1024]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x27, #8]
	ldr x12, [x28, #1000]
	ldr x13, [x28, #1032]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x27, #16]
	ldr x12, [x28, #1008]
	ldr x13, [x28, #1040]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x27, #24]
	add x0, x24, #0
	ldr x24, [x28, #30392]
	ldr x30, [x28, #30400]
	ldr x25, [x28, #30408]
	ldr x26, [x28, #30416]
	ldr x27, [x28, #30424]
	ldr x28, [x28, #30432]
	b 21b
	.p2align 6

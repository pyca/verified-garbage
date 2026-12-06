// The functions of `src/internal/vg_mlkem768_decaps_matrix_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_decaps_matrix_core:
	ldr x9, [x0, #7008]
	cbz x9, 20f
	str x24, [x3, #21720]
	str x30, [x3, #21728]
	str x25, [x3, #21736]
	str x26, [x3, #21744]
	str x27, [x3, #21752]
	str x28, [x3, #21760]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x2, #0
	add x28, x3, #0
	movz x24, #1, lsl #0
	add x0, x26, #0
	movz x1, #320, lsl #0
	movz x2, #10, lsl #0
	movz x3, #18584, lsl #0
	add x3, x28, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #18584, lsl #0
	add x0, x28, x0
	movz x1, #13464, lsl #0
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
	movz x0, #13464, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #320
	movz x1, #320, lsl #0
	movz x2, #10, lsl #0
	movz x3, #18584, lsl #0
	add x3, x28, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #18584, lsl #0
	add x0, x28, x0
	movz x1, #14488, lsl #0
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
	movz x0, #14488, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #640
	movz x1, #320, lsl #0
	movz x2, #10, lsl #0
	movz x3, #18584, lsl #0
	add x3, x28, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #18584, lsl #0
	add x0, x28, x0
	movz x1, #15512, lsl #0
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
	movz x0, #15512, lsl #0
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
25:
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
	cbnz x11, 25b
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
	movz x0, #17560, lsl #0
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
28:
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movz x1, #4248, lsl #0
	add x1, x28, x1
	movz x2, #13464, lsl #0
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
	movz x2, #14488, lsl #0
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
	movz x2, #15512, lsl #0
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
	cbnz x11, 28b
	movz x0, #17560, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #17560, lsl #0
	add x0, x28, x0
	movz x1, #18584, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
29:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 29b
	add x0, x26, #960
	movz x1, #128, lsl #0
	movz x2, #4, lsl #0
	movz x3, #16536, lsl #0
	add x3, x28, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #16536, lsl #0
	add x0, x28, x0
	movz x1, #18584, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_sub}
	movz x0, #16536, lsl #0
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
	add x2, x25, #2336
	ldr x9, [x2, #0]
	ldr x10, [x28, #32]
	eor x9, x9, x10
	str x9, [x28, #32]
	add x2, x25, #2344
	ldr x9, [x2, #0]
	ldr x10, [x28, #40]
	eor x9, x9, x10
	str x9, [x28, #40]
	add x2, x25, #2352
	ldr x9, [x2, #0]
	ldr x10, [x28, #48]
	eor x9, x9, x10
	str x9, [x28, #48]
	add x2, x25, #2360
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
	ldr x9, [x25, #2304]
	str x9, [x28, #840]
	ldr x9, [x25, #2312]
	str x9, [x28, #848]
	ldr x9, [x25, #2320]
	str x9, [x28, #856]
	ldr x9, [x25, #2328]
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
	ldr x9, [x25, #2368]
	str x9, [x28, #20600]
	ldr x9, [x25, #2376]
	str x9, [x28, #20608]
	ldr x9, [x25, #2384]
	str x9, [x28, #20616]
	ldr x9, [x25, #2392]
	str x9, [x28, #20624]
	ldr x9, [x26, #0]
	str x9, [x28, #20632]
	ldr x9, [x26, #8]
	str x9, [x28, #20640]
	ldr x9, [x26, #16]
	str x9, [x28, #20648]
	ldr x9, [x26, #24]
	str x9, [x28, #20656]
	ldr x9, [x26, #32]
	str x9, [x28, #20664]
	ldr x9, [x26, #40]
	str x9, [x28, #20672]
	ldr x9, [x26, #48]
	str x9, [x28, #20680]
	ldr x9, [x26, #56]
	str x9, [x28, #20688]
	ldr x9, [x26, #64]
	str x9, [x28, #20696]
	ldr x9, [x26, #72]
	str x9, [x28, #20704]
	ldr x9, [x26, #80]
	str x9, [x28, #20712]
	ldr x9, [x26, #88]
	str x9, [x28, #20720]
	ldr x9, [x26, #96]
	str x9, [x28, #20728]
	ldr x9, [x26, #104]
	str x9, [x28, #20736]
	ldr x9, [x26, #112]
	str x9, [x28, #20744]
	ldr x9, [x26, #120]
	str x9, [x28, #20752]
	ldr x9, [x26, #128]
	str x9, [x28, #20760]
	ldr x9, [x26, #136]
	str x9, [x28, #20768]
	ldr x9, [x26, #144]
	str x9, [x28, #20776]
	ldr x9, [x26, #152]
	str x9, [x28, #20784]
	ldr x9, [x26, #160]
	str x9, [x28, #20792]
	ldr x9, [x26, #168]
	str x9, [x28, #20800]
	ldr x9, [x26, #176]
	str x9, [x28, #20808]
	ldr x9, [x26, #184]
	str x9, [x28, #20816]
	ldr x9, [x26, #192]
	str x9, [x28, #20824]
	ldr x9, [x26, #200]
	str x9, [x28, #20832]
	ldr x9, [x26, #208]
	str x9, [x28, #20840]
	ldr x9, [x26, #216]
	str x9, [x28, #20848]
	ldr x9, [x26, #224]
	str x9, [x28, #20856]
	ldr x9, [x26, #232]
	str x9, [x28, #20864]
	ldr x9, [x26, #240]
	str x9, [x28, #20872]
	ldr x9, [x26, #248]
	str x9, [x28, #20880]
	ldr x9, [x26, #256]
	str x9, [x28, #20888]
	ldr x9, [x26, #264]
	str x9, [x28, #20896]
	ldr x9, [x26, #272]
	str x9, [x28, #20904]
	ldr x9, [x26, #280]
	str x9, [x28, #20912]
	ldr x9, [x26, #288]
	str x9, [x28, #20920]
	ldr x9, [x26, #296]
	str x9, [x28, #20928]
	ldr x9, [x26, #304]
	str x9, [x28, #20936]
	ldr x9, [x26, #312]
	str x9, [x28, #20944]
	ldr x9, [x26, #320]
	str x9, [x28, #20952]
	ldr x9, [x26, #328]
	str x9, [x28, #20960]
	ldr x9, [x26, #336]
	str x9, [x28, #20968]
	ldr x9, [x26, #344]
	str x9, [x28, #20976]
	ldr x9, [x26, #352]
	str x9, [x28, #20984]
	ldr x9, [x26, #360]
	str x9, [x28, #20992]
	ldr x9, [x26, #368]
	str x9, [x28, #21000]
	ldr x9, [x26, #376]
	str x9, [x28, #21008]
	ldr x9, [x26, #384]
	str x9, [x28, #21016]
	ldr x9, [x26, #392]
	str x9, [x28, #21024]
	ldr x9, [x26, #400]
	str x9, [x28, #21032]
	ldr x9, [x26, #408]
	str x9, [x28, #21040]
	ldr x9, [x26, #416]
	str x9, [x28, #21048]
	ldr x9, [x26, #424]
	str x9, [x28, #21056]
	ldr x9, [x26, #432]
	str x9, [x28, #21064]
	ldr x9, [x26, #440]
	str x9, [x28, #21072]
	ldr x9, [x26, #448]
	str x9, [x28, #21080]
	ldr x9, [x26, #456]
	str x9, [x28, #21088]
	ldr x9, [x26, #464]
	str x9, [x28, #21096]
	ldr x9, [x26, #472]
	str x9, [x28, #21104]
	ldr x9, [x26, #480]
	str x9, [x28, #21112]
	ldr x9, [x26, #488]
	str x9, [x28, #21120]
	ldr x9, [x26, #496]
	str x9, [x28, #21128]
	ldr x9, [x26, #504]
	str x9, [x28, #21136]
	ldr x9, [x26, #512]
	str x9, [x28, #21144]
	ldr x9, [x26, #520]
	str x9, [x28, #21152]
	ldr x9, [x26, #528]
	str x9, [x28, #21160]
	ldr x9, [x26, #536]
	str x9, [x28, #21168]
	ldr x9, [x26, #544]
	str x9, [x28, #21176]
	ldr x9, [x26, #552]
	str x9, [x28, #21184]
	ldr x9, [x26, #560]
	str x9, [x28, #21192]
	ldr x9, [x26, #568]
	str x9, [x28, #21200]
	ldr x9, [x26, #576]
	str x9, [x28, #21208]
	ldr x9, [x26, #584]
	str x9, [x28, #21216]
	ldr x9, [x26, #592]
	str x9, [x28, #21224]
	ldr x9, [x26, #600]
	str x9, [x28, #21232]
	ldr x9, [x26, #608]
	str x9, [x28, #21240]
	ldr x9, [x26, #616]
	str x9, [x28, #21248]
	ldr x9, [x26, #624]
	str x9, [x28, #21256]
	ldr x9, [x26, #632]
	str x9, [x28, #21264]
	ldr x9, [x26, #640]
	str x9, [x28, #21272]
	ldr x9, [x26, #648]
	str x9, [x28, #21280]
	ldr x9, [x26, #656]
	str x9, [x28, #21288]
	ldr x9, [x26, #664]
	str x9, [x28, #21296]
	ldr x9, [x26, #672]
	str x9, [x28, #21304]
	ldr x9, [x26, #680]
	str x9, [x28, #21312]
	ldr x9, [x26, #688]
	str x9, [x28, #21320]
	ldr x9, [x26, #696]
	str x9, [x28, #21328]
	ldr x9, [x26, #704]
	str x9, [x28, #21336]
	ldr x9, [x26, #712]
	str x9, [x28, #21344]
	ldr x9, [x26, #720]
	str x9, [x28, #21352]
	ldr x9, [x26, #728]
	str x9, [x28, #21360]
	ldr x9, [x26, #736]
	str x9, [x28, #21368]
	ldr x9, [x26, #744]
	str x9, [x28, #21376]
	ldr x9, [x26, #752]
	str x9, [x28, #21384]
	ldr x9, [x26, #760]
	str x9, [x28, #21392]
	ldr x9, [x26, #768]
	str x9, [x28, #21400]
	ldr x9, [x26, #776]
	str x9, [x28, #21408]
	ldr x9, [x26, #784]
	str x9, [x28, #21416]
	ldr x9, [x26, #792]
	str x9, [x28, #21424]
	ldr x9, [x26, #800]
	str x9, [x28, #21432]
	ldr x9, [x26, #808]
	str x9, [x28, #21440]
	ldr x9, [x26, #816]
	str x9, [x28, #21448]
	ldr x9, [x26, #824]
	str x9, [x28, #21456]
	ldr x9, [x26, #832]
	str x9, [x28, #21464]
	ldr x9, [x26, #840]
	str x9, [x28, #21472]
	ldr x9, [x26, #848]
	str x9, [x28, #21480]
	ldr x9, [x26, #856]
	str x9, [x28, #21488]
	ldr x9, [x26, #864]
	str x9, [x28, #21496]
	ldr x9, [x26, #872]
	str x9, [x28, #21504]
	ldr x9, [x26, #880]
	str x9, [x28, #21512]
	ldr x9, [x26, #888]
	str x9, [x28, #21520]
	ldr x9, [x26, #896]
	str x9, [x28, #21528]
	ldr x9, [x26, #904]
	str x9, [x28, #21536]
	ldr x9, [x26, #912]
	str x9, [x28, #21544]
	ldr x9, [x26, #920]
	str x9, [x28, #21552]
	ldr x9, [x26, #928]
	str x9, [x28, #21560]
	ldr x9, [x26, #936]
	str x9, [x28, #21568]
	ldr x9, [x26, #944]
	str x9, [x28, #21576]
	ldr x9, [x26, #952]
	str x9, [x28, #21584]
	ldr x9, [x26, #960]
	str x9, [x28, #21592]
	ldr x9, [x26, #968]
	str x9, [x28, #21600]
	ldr x9, [x26, #976]
	str x9, [x28, #21608]
	ldr x9, [x26, #984]
	str x9, [x28, #21616]
	ldr x9, [x26, #992]
	str x9, [x28, #21624]
	ldr x9, [x26, #1000]
	str x9, [x28, #21632]
	ldr x9, [x26, #1008]
	str x9, [x28, #21640]
	ldr x9, [x26, #1016]
	str x9, [x28, #21648]
	ldr x9, [x26, #1024]
	str x9, [x28, #21656]
	ldr x9, [x26, #1032]
	str x9, [x28, #21664]
	ldr x9, [x26, #1040]
	str x9, [x28, #21672]
	ldr x9, [x26, #1048]
	str x9, [x28, #21680]
	ldr x9, [x26, #1056]
	str x9, [x28, #21688]
	ldr x9, [x26, #1064]
	str x9, [x28, #21696]
	ldr x9, [x26, #1072]
	str x9, [x28, #21704]
	ldr x9, [x26, #1080]
	str x9, [x28, #21712]
	movz x1, #20600, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #20736, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #20872, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #21008, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #21144, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #21280, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #21416, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #21552, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_absorb_136}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x28, #21688]
	ldr x10, [x28, #0]
	eor x9, x9, x10
	str x9, [x28, #0]
	ldr x9, [x28, #21696]
	ldr x10, [x28, #8]
	eor x9, x9, x10
	str x9, [x28, #8]
	ldr x9, [x28, #21704]
	ldr x10, [x28, #16]
	eor x9, x9, x10
	str x9, [x28, #16]
	ldr x9, [x28, #21712]
	ldr x10, [x28, #24]
	eor x9, x9, x10
	str x9, [x28, #24]
	ldrb w9, [x28, #32]
	movz x10, #31, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #32]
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
	add x1, x28, #944
	movz x2, #7936, lsl #0
	bl {vg_mlkem_prf_block}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x2, #17560, lsl #0
	add x2, x28, x2
	bl {vg_mlkem_prf_out}
	add x1, x28, #944
	movz x2, #7937, lsl #0
	bl {vg_mlkem_prf_block}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x2, #17728, lsl #0
	add x2, x28, x2
	bl {vg_mlkem_prf_out}
	add x1, x28, #944
	movz x2, #7938, lsl #0
	bl {vg_mlkem_prf_block}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x2, #17896, lsl #0
	add x2, x28, x2
	bl {vg_mlkem_prf_out}
	add x1, x28, #944
	movz x2, #7939, lsl #0
	bl {vg_mlkem_prf_block}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x2, #18064, lsl #0
	add x2, x28, x2
	bl {vg_mlkem_prf_out}
	add x1, x28, #944
	movz x2, #7940, lsl #0
	bl {vg_mlkem_prf_block}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x2, #18232, lsl #0
	add x2, x28, x2
	bl {vg_mlkem_prf_out}
	add x1, x28, #944
	movz x2, #7941, lsl #0
	bl {vg_mlkem_prf_block}
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	movz x2, #18400, lsl #0
	add x2, x28, x2
	bl {vg_mlkem_prf_out}
	movz x0, #4248, lsl #0
	add x0, x28, x0
	add x1, x25, #2400
	movz x2, #32, lsl #0
210:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 210b
	movz x0, #5272, lsl #0
	add x0, x28, x0
	add x1, x25, #2912
	movz x2, #32, lsl #0
211:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 211b
	movz x0, #6296, lsl #0
	add x0, x28, x0
	add x1, x25, #3424
	movz x2, #32, lsl #0
212:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 212b
	movz x0, #7320, lsl #0
	add x0, x28, x0
	add x1, x25, #3936
	movz x2, #32, lsl #0
213:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 213b
	movz x0, #8344, lsl #0
	add x0, x28, x0
	movz x1, #4448, lsl #0
	add x1, x25, x1
	movz x2, #32, lsl #0
214:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 214b
	movz x0, #9368, lsl #0
	add x0, x28, x0
	movz x1, #4960, lsl #0
	add x1, x25, x1
	movz x2, #32, lsl #0
215:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 215b
	movz x0, #10392, lsl #0
	add x0, x28, x0
	movz x1, #5472, lsl #0
	add x1, x25, x1
	movz x2, #32, lsl #0
216:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 216b
	movz x0, #11416, lsl #0
	add x0, x28, x0
	movz x1, #5984, lsl #0
	add x1, x25, x1
	movz x2, #32, lsl #0
217:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 217b
	movz x0, #12440, lsl #0
	add x0, x28, x0
	movz x1, #6496, lsl #0
	add x1, x25, x1
	movz x2, #32, lsl #0
218:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 218b
	movz x9, #6, lsl #0
	strb w9, [x28, #976]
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
	add x2, x28, #944
	ldr x9, [x2, #0]
	ldr x10, [x28, #0]
	eor x9, x9, x10
	str x9, [x28, #0]
	add x2, x28, #952
	ldr x9, [x2, #0]
	ldr x10, [x28, #8]
	eor x9, x9, x10
	str x9, [x28, #8]
	add x2, x28, #960
	ldr x9, [x2, #0]
	ldr x10, [x28, #16]
	eor x9, x9, x10
	str x9, [x28, #16]
	add x2, x28, #968
	ldr x9, [x2, #0]
	ldr x10, [x28, #24]
	eor x9, x9, x10
	str x9, [x28, #24]
	add x2, x28, #976
	ldrb w9, [x2, #0]
	ldrb w10, [x28, #32]
	eor x9, x9, x10
	strb w9, [x28, #32]
	ldrb w9, [x28, #33]
	movz x10, #31, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #33]
	ldrb w9, [x28, #135]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #135]
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x28, #0]
	add x2, x28, #1048
	str x9, [x2, #0]
	ldr x9, [x28, #8]
	add x2, x28, #1056
	str x9, [x2, #0]
	ldr x9, [x28, #16]
	add x2, x28, #1064
	str x9, [x2, #0]
	ldr x9, [x28, #24]
	add x2, x28, #1072
	str x9, [x2, #0]
	ldr x9, [x28, #32]
	add x2, x28, #1080
	str x9, [x2, #0]
	ldr x9, [x28, #40]
	add x2, x28, #1088
	str x9, [x2, #0]
	ldr x9, [x28, #48]
	add x2, x28, #1096
	str x9, [x2, #0]
	ldr x9, [x28, #56]
	add x2, x28, #1104
	str x9, [x2, #0]
	ldr x9, [x28, #64]
	add x2, x28, #1112
	str x9, [x2, #0]
	ldr x9, [x28, #72]
	add x2, x28, #1120
	str x9, [x2, #0]
	ldr x9, [x28, #80]
	add x2, x28, #1128
	str x9, [x2, #0]
	ldr x9, [x28, #88]
	add x2, x28, #1136
	str x9, [x2, #0]
	ldr x9, [x28, #96]
	add x2, x28, #1144
	str x9, [x2, #0]
	ldr x9, [x28, #104]
	add x2, x28, #1152
	str x9, [x2, #0]
	ldr x9, [x28, #112]
	add x2, x28, #1160
	str x9, [x2, #0]
	ldr x9, [x28, #120]
	add x2, x28, #1168
	str x9, [x2, #0]
	ldr x30, [x28, #800]
	add x0, x28, #1048
	movz x1, #16536, lsl #0
	add x1, x28, x1
	bl {vg_mlkem16_cbd2}
	add x0, x25, #1152
	movz x1, #20632, lsl #0
	add x1, x28, x1
	bl {vg_mlkem768_enc_rest_6}
	add x0, x26, #0
	movz x1, #20632, lsl #0
	add x1, x28, x1
	movz x2, #136, lsl #0
	movz x10, #0, lsl #0
219:
	ldr x9, [x0, #0]
	ldr x11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #8
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 219b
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
	ldr x24, [x28, #21720]
	ldr x30, [x28, #21728]
	ldr x25, [x28, #21736]
	ldr x26, [x28, #21744]
	ldr x27, [x28, #21752]
	ldr x28, [x28, #21760]
21:
	ret
20:
	str x24, [x3, #21720]
	str x30, [x3, #21728]
	str x25, [x3, #21736]
	str x26, [x3, #21744]
	str x27, [x3, #21752]
	str x28, [x3, #21760]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x2, #0
	add x28, x3, #0
	movz x24, #1, lsl #0
	add x0, x26, #0
	movz x1, #320, lsl #0
	movz x2, #10, lsl #0
	movz x3, #18584, lsl #0
	add x3, x28, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #18584, lsl #0
	add x0, x28, x0
	movz x1, #13464, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
220:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 220b
	movz x0, #13464, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #320
	movz x1, #320, lsl #0
	movz x2, #10, lsl #0
	movz x3, #18584, lsl #0
	add x3, x28, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #18584, lsl #0
	add x0, x28, x0
	movz x1, #14488, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
221:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 221b
	movz x0, #14488, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #640
	movz x1, #320, lsl #0
	movz x2, #10, lsl #0
	movz x3, #18584, lsl #0
	add x3, x28, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #18584, lsl #0
	add x0, x28, x0
	movz x1, #15512, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
222:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	uzp1 v2.8h, v0.8h, v1.8h
	str q2, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x10, x10, #1
	cbnz x10, 222b
	movz x0, #15512, lsl #0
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
223:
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
	cbnz x11, 223b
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
224:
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
	cbnz x11, 224b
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
225:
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
	cbnz x11, 225b
	movz x0, #17560, lsl #0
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
226:
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movz x1, #4248, lsl #0
	add x1, x28, x1
	movz x2, #13464, lsl #0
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
	movz x2, #14488, lsl #0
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
	movz x2, #15512, lsl #0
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
	cbnz x11, 226b
	movz x0, #17560, lsl #0
	add x0, x28, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #17560, lsl #0
	add x0, x28, x0
	movz x1, #18584, lsl #0
	add x1, x28, x1
	movz x10, #32, lsl #0
	movi v29.2d, #0
227:
	ldr q0, [x0, #0]
	zip1 v1.8h, v0.8h, v29.8h
	zip2 v2.8h, v0.8h, v29.8h
	str q1, [x1, #0]
	str q2, [x1, #16]
	add x0, x0, #16
	add x1, x1, #32
	sub x10, x10, #1
	cbnz x10, 227b
	add x0, x26, #960
	movz x1, #128, lsl #0
	movz x2, #4, lsl #0
	movz x3, #16536, lsl #0
	add x3, x28, x3
	bl {vg_mlkem_decode_decompress}
	movz x0, #16536, lsl #0
	add x0, x28, x0
	movz x1, #18584, lsl #0
	add x1, x28, x1
	bl {vg_mlkem_sub}
	movz x0, #16536, lsl #0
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
	add x2, x25, #2336
	ldr x9, [x2, #0]
	ldr x10, [x28, #32]
	eor x9, x9, x10
	str x9, [x28, #32]
	add x2, x25, #2344
	ldr x9, [x2, #0]
	ldr x10, [x28, #40]
	eor x9, x9, x10
	str x9, [x28, #40]
	add x2, x25, #2352
	ldr x9, [x2, #0]
	ldr x10, [x28, #48]
	eor x9, x9, x10
	str x9, [x28, #48]
	add x2, x25, #2360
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
	ldr x9, [x25, #2304]
	str x9, [x28, #840]
	ldr x9, [x25, #2312]
	str x9, [x28, #848]
	ldr x9, [x25, #2320]
	str x9, [x28, #856]
	ldr x9, [x25, #2328]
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
	ldr x9, [x25, #2368]
	str x9, [x28, #20600]
	ldr x9, [x25, #2376]
	str x9, [x28, #20608]
	ldr x9, [x25, #2384]
	str x9, [x28, #20616]
	ldr x9, [x25, #2392]
	str x9, [x28, #20624]
	ldr x9, [x26, #0]
	str x9, [x28, #20632]
	ldr x9, [x26, #8]
	str x9, [x28, #20640]
	ldr x9, [x26, #16]
	str x9, [x28, #20648]
	ldr x9, [x26, #24]
	str x9, [x28, #20656]
	ldr x9, [x26, #32]
	str x9, [x28, #20664]
	ldr x9, [x26, #40]
	str x9, [x28, #20672]
	ldr x9, [x26, #48]
	str x9, [x28, #20680]
	ldr x9, [x26, #56]
	str x9, [x28, #20688]
	ldr x9, [x26, #64]
	str x9, [x28, #20696]
	ldr x9, [x26, #72]
	str x9, [x28, #20704]
	ldr x9, [x26, #80]
	str x9, [x28, #20712]
	ldr x9, [x26, #88]
	str x9, [x28, #20720]
	ldr x9, [x26, #96]
	str x9, [x28, #20728]
	ldr x9, [x26, #104]
	str x9, [x28, #20736]
	ldr x9, [x26, #112]
	str x9, [x28, #20744]
	ldr x9, [x26, #120]
	str x9, [x28, #20752]
	ldr x9, [x26, #128]
	str x9, [x28, #20760]
	ldr x9, [x26, #136]
	str x9, [x28, #20768]
	ldr x9, [x26, #144]
	str x9, [x28, #20776]
	ldr x9, [x26, #152]
	str x9, [x28, #20784]
	ldr x9, [x26, #160]
	str x9, [x28, #20792]
	ldr x9, [x26, #168]
	str x9, [x28, #20800]
	ldr x9, [x26, #176]
	str x9, [x28, #20808]
	ldr x9, [x26, #184]
	str x9, [x28, #20816]
	ldr x9, [x26, #192]
	str x9, [x28, #20824]
	ldr x9, [x26, #200]
	str x9, [x28, #20832]
	ldr x9, [x26, #208]
	str x9, [x28, #20840]
	ldr x9, [x26, #216]
	str x9, [x28, #20848]
	ldr x9, [x26, #224]
	str x9, [x28, #20856]
	ldr x9, [x26, #232]
	str x9, [x28, #20864]
	ldr x9, [x26, #240]
	str x9, [x28, #20872]
	ldr x9, [x26, #248]
	str x9, [x28, #20880]
	ldr x9, [x26, #256]
	str x9, [x28, #20888]
	ldr x9, [x26, #264]
	str x9, [x28, #20896]
	ldr x9, [x26, #272]
	str x9, [x28, #20904]
	ldr x9, [x26, #280]
	str x9, [x28, #20912]
	ldr x9, [x26, #288]
	str x9, [x28, #20920]
	ldr x9, [x26, #296]
	str x9, [x28, #20928]
	ldr x9, [x26, #304]
	str x9, [x28, #20936]
	ldr x9, [x26, #312]
	str x9, [x28, #20944]
	ldr x9, [x26, #320]
	str x9, [x28, #20952]
	ldr x9, [x26, #328]
	str x9, [x28, #20960]
	ldr x9, [x26, #336]
	str x9, [x28, #20968]
	ldr x9, [x26, #344]
	str x9, [x28, #20976]
	ldr x9, [x26, #352]
	str x9, [x28, #20984]
	ldr x9, [x26, #360]
	str x9, [x28, #20992]
	ldr x9, [x26, #368]
	str x9, [x28, #21000]
	ldr x9, [x26, #376]
	str x9, [x28, #21008]
	ldr x9, [x26, #384]
	str x9, [x28, #21016]
	ldr x9, [x26, #392]
	str x9, [x28, #21024]
	ldr x9, [x26, #400]
	str x9, [x28, #21032]
	ldr x9, [x26, #408]
	str x9, [x28, #21040]
	ldr x9, [x26, #416]
	str x9, [x28, #21048]
	ldr x9, [x26, #424]
	str x9, [x28, #21056]
	ldr x9, [x26, #432]
	str x9, [x28, #21064]
	ldr x9, [x26, #440]
	str x9, [x28, #21072]
	ldr x9, [x26, #448]
	str x9, [x28, #21080]
	ldr x9, [x26, #456]
	str x9, [x28, #21088]
	ldr x9, [x26, #464]
	str x9, [x28, #21096]
	ldr x9, [x26, #472]
	str x9, [x28, #21104]
	ldr x9, [x26, #480]
	str x9, [x28, #21112]
	ldr x9, [x26, #488]
	str x9, [x28, #21120]
	ldr x9, [x26, #496]
	str x9, [x28, #21128]
	ldr x9, [x26, #504]
	str x9, [x28, #21136]
	ldr x9, [x26, #512]
	str x9, [x28, #21144]
	ldr x9, [x26, #520]
	str x9, [x28, #21152]
	ldr x9, [x26, #528]
	str x9, [x28, #21160]
	ldr x9, [x26, #536]
	str x9, [x28, #21168]
	ldr x9, [x26, #544]
	str x9, [x28, #21176]
	ldr x9, [x26, #552]
	str x9, [x28, #21184]
	ldr x9, [x26, #560]
	str x9, [x28, #21192]
	ldr x9, [x26, #568]
	str x9, [x28, #21200]
	ldr x9, [x26, #576]
	str x9, [x28, #21208]
	ldr x9, [x26, #584]
	str x9, [x28, #21216]
	ldr x9, [x26, #592]
	str x9, [x28, #21224]
	ldr x9, [x26, #600]
	str x9, [x28, #21232]
	ldr x9, [x26, #608]
	str x9, [x28, #21240]
	ldr x9, [x26, #616]
	str x9, [x28, #21248]
	ldr x9, [x26, #624]
	str x9, [x28, #21256]
	ldr x9, [x26, #632]
	str x9, [x28, #21264]
	ldr x9, [x26, #640]
	str x9, [x28, #21272]
	ldr x9, [x26, #648]
	str x9, [x28, #21280]
	ldr x9, [x26, #656]
	str x9, [x28, #21288]
	ldr x9, [x26, #664]
	str x9, [x28, #21296]
	ldr x9, [x26, #672]
	str x9, [x28, #21304]
	ldr x9, [x26, #680]
	str x9, [x28, #21312]
	ldr x9, [x26, #688]
	str x9, [x28, #21320]
	ldr x9, [x26, #696]
	str x9, [x28, #21328]
	ldr x9, [x26, #704]
	str x9, [x28, #21336]
	ldr x9, [x26, #712]
	str x9, [x28, #21344]
	ldr x9, [x26, #720]
	str x9, [x28, #21352]
	ldr x9, [x26, #728]
	str x9, [x28, #21360]
	ldr x9, [x26, #736]
	str x9, [x28, #21368]
	ldr x9, [x26, #744]
	str x9, [x28, #21376]
	ldr x9, [x26, #752]
	str x9, [x28, #21384]
	ldr x9, [x26, #760]
	str x9, [x28, #21392]
	ldr x9, [x26, #768]
	str x9, [x28, #21400]
	ldr x9, [x26, #776]
	str x9, [x28, #21408]
	ldr x9, [x26, #784]
	str x9, [x28, #21416]
	ldr x9, [x26, #792]
	str x9, [x28, #21424]
	ldr x9, [x26, #800]
	str x9, [x28, #21432]
	ldr x9, [x26, #808]
	str x9, [x28, #21440]
	ldr x9, [x26, #816]
	str x9, [x28, #21448]
	ldr x9, [x26, #824]
	str x9, [x28, #21456]
	ldr x9, [x26, #832]
	str x9, [x28, #21464]
	ldr x9, [x26, #840]
	str x9, [x28, #21472]
	ldr x9, [x26, #848]
	str x9, [x28, #21480]
	ldr x9, [x26, #856]
	str x9, [x28, #21488]
	ldr x9, [x26, #864]
	str x9, [x28, #21496]
	ldr x9, [x26, #872]
	str x9, [x28, #21504]
	ldr x9, [x26, #880]
	str x9, [x28, #21512]
	ldr x9, [x26, #888]
	str x9, [x28, #21520]
	ldr x9, [x26, #896]
	str x9, [x28, #21528]
	ldr x9, [x26, #904]
	str x9, [x28, #21536]
	ldr x9, [x26, #912]
	str x9, [x28, #21544]
	ldr x9, [x26, #920]
	str x9, [x28, #21552]
	ldr x9, [x26, #928]
	str x9, [x28, #21560]
	ldr x9, [x26, #936]
	str x9, [x28, #21568]
	ldr x9, [x26, #944]
	str x9, [x28, #21576]
	ldr x9, [x26, #952]
	str x9, [x28, #21584]
	ldr x9, [x26, #960]
	str x9, [x28, #21592]
	ldr x9, [x26, #968]
	str x9, [x28, #21600]
	ldr x9, [x26, #976]
	str x9, [x28, #21608]
	ldr x9, [x26, #984]
	str x9, [x28, #21616]
	ldr x9, [x26, #992]
	str x9, [x28, #21624]
	ldr x9, [x26, #1000]
	str x9, [x28, #21632]
	ldr x9, [x26, #1008]
	str x9, [x28, #21640]
	ldr x9, [x26, #1016]
	str x9, [x28, #21648]
	ldr x9, [x26, #1024]
	str x9, [x28, #21656]
	ldr x9, [x26, #1032]
	str x9, [x28, #21664]
	ldr x9, [x26, #1040]
	str x9, [x28, #21672]
	ldr x9, [x26, #1048]
	str x9, [x28, #21680]
	ldr x9, [x26, #1056]
	str x9, [x28, #21688]
	ldr x9, [x26, #1064]
	str x9, [x28, #21696]
	ldr x9, [x26, #1072]
	str x9, [x28, #21704]
	ldr x9, [x26, #1080]
	str x9, [x28, #21712]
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
	movz x1, #20600, lsl #0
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
	movz x1, #20736, lsl #0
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
	movz x1, #20872, lsl #0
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
	cbz x6, 228f
	b 229f
228:
	bl {vg_mlkem_extra_pair_w16}
229:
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
	movz x10, #256, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	movz x1, #21008, lsl #0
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
	movz x1, #21144, lsl #0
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
	movz x1, #21280, lsl #0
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
	cbz x6, 230f
	b 231f
230:
	bl {vg_mlkem_extra_pair_w16}
231:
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
	movz x9, #257, lsl #0
	movz x10, #258, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	movz x1, #21416, lsl #0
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
	movz x1, #21552, lsl #0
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
	ldr x9, [x28, #21688]
	ldr x10, [x28, #0]
	eor x9, x9, x10
	str x9, [x28, #0]
	ldr x9, [x28, #21696]
	ldr x10, [x28, #8]
	eor x9, x9, x10
	str x9, [x28, #8]
	ldr x9, [x28, #21704]
	ldr x10, [x28, #16]
	eor x9, x9, x10
	str x9, [x28, #16]
	ldr x9, [x28, #21712]
	ldr x10, [x28, #24]
	eor x9, x9, x10
	str x9, [x28, #24]
	ldrb w9, [x28, #32]
	movz x10, #31, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #32]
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
	cbz x6, 232f
	b 233f
232:
	bl {vg_mlkem_extra_pair_w16}
233:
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
	bl {vg_mlkem768_pair_prf_840_1176_4248_944_17560_6_0_3}
	bl {vg_mlkem768_last_prf_3}
	movz x9, #6, lsl #0
	strb w9, [x28, #976]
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
	add x2, x28, #944
	ldr x9, [x2, #0]
	ldr x10, [x28, #0]
	eor x9, x9, x10
	str x9, [x28, #0]
	add x2, x28, #952
	ldr x9, [x2, #0]
	ldr x10, [x28, #8]
	eor x9, x9, x10
	str x9, [x28, #8]
	add x2, x28, #960
	ldr x9, [x2, #0]
	ldr x10, [x28, #16]
	eor x9, x9, x10
	str x9, [x28, #16]
	add x2, x28, #968
	ldr x9, [x2, #0]
	ldr x10, [x28, #24]
	eor x9, x9, x10
	str x9, [x28, #24]
	add x2, x28, #976
	ldrb w9, [x2, #0]
	ldrb w10, [x28, #32]
	eor x9, x9, x10
	strb w9, [x28, #32]
	ldrb w9, [x28, #33]
	movz x10, #31, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #33]
	ldrb w9, [x28, #135]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x28, #135]
	add x0, x28, #0
	add x1, x28, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x28, #0]
	add x2, x28, #1048
	str x9, [x2, #0]
	ldr x9, [x28, #8]
	add x2, x28, #1056
	str x9, [x2, #0]
	ldr x9, [x28, #16]
	add x2, x28, #1064
	str x9, [x2, #0]
	ldr x9, [x28, #24]
	add x2, x28, #1072
	str x9, [x2, #0]
	ldr x9, [x28, #32]
	add x2, x28, #1080
	str x9, [x2, #0]
	ldr x9, [x28, #40]
	add x2, x28, #1088
	str x9, [x2, #0]
	ldr x9, [x28, #48]
	add x2, x28, #1096
	str x9, [x2, #0]
	ldr x9, [x28, #56]
	add x2, x28, #1104
	str x9, [x2, #0]
	ldr x9, [x28, #64]
	add x2, x28, #1112
	str x9, [x2, #0]
	ldr x9, [x28, #72]
	add x2, x28, #1120
	str x9, [x2, #0]
	ldr x9, [x28, #80]
	add x2, x28, #1128
	str x9, [x2, #0]
	ldr x9, [x28, #88]
	add x2, x28, #1136
	str x9, [x2, #0]
	ldr x9, [x28, #96]
	add x2, x28, #1144
	str x9, [x2, #0]
	ldr x9, [x28, #104]
	add x2, x28, #1152
	str x9, [x2, #0]
	ldr x9, [x28, #112]
	add x2, x28, #1160
	str x9, [x2, #0]
	ldr x9, [x28, #120]
	add x2, x28, #1168
	str x9, [x2, #0]
	ldr x30, [x28, #800]
	add x0, x28, #1048
	movz x1, #16536, lsl #0
	add x1, x28, x1
	bl {vg_mlkem16_cbd2}
	add x0, x25, #1152
	movz x1, #20632, lsl #0
	add x1, x28, x1
	bl {vg_mlkem768_enc_rest_6}
	add x0, x26, #0
	movz x1, #20632, lsl #0
	add x1, x28, x1
	movz x2, #136, lsl #0
	movz x10, #0, lsl #0
234:
	ldr x9, [x0, #0]
	ldr x11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #8
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 234b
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
	ldr x24, [x28, #21720]
	ldr x30, [x28, #21728]
	ldr x25, [x28, #21736]
	ldr x26, [x28, #21744]
	ldr x27, [x28, #21752]
	ldr x28, [x28, #21760]
	b 21b
	.p2align 6

// The functions of `src/camellia.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_expand_key:
	sub sp, sp, #160
	add x3, sp, #0
	add x5, x3, #0
	add x3, x1, #0
	str x19, [x5, #0]
	str x20, [x5, #8]
	str x21, [x5, #16]
	str x22, [x5, #24]
	str x23, [x5, #32]
	str x24, [x5, #40]
	str x25, [x5, #48]
	str x26, [x5, #56]
	str x27, [x5, #64]
	str x28, [x5, #72]
	ldr x21, [x0, #0]
	str x21, [x5, #80]
	ldr x21, [x0, #8]
	str x21, [x5, #88]
	sub x22, x3, #16
	cbz x22, 20f
	ldr x21, [x0, #16]
	str x21, [x5, #96]
	sub x22, x3, #24
	cbz x22, 22f
	ldr x21, [x0, #24]
	str x21, [x5, #104]
	b 23f
22:
	movz x24, #0, lsl #0
	sub x24, x24, #1
	eor x21, x21, x24
	str x21, [x5, #104]
23:
	b 21f
20:
	movz x21, #0, lsl #0
	str x21, [x5, #96]
	str x21, [x5, #104]
21:
	sub x21, x3, #16
	movz x6, #33392, lsl #0
	movk x6, #60460, lsl #16
	movk x6, #10163, lsl #32
	movk x6, #58816, lsl #48
	movz x7, #34276, lsl #0
	movk x7, #13655, lsl #16
	movk x7, #3306, lsl #32
	movk x7, #16814, lsl #48
	mov v16.d[0], x6
	mov v16.d[1], x7
	movz x6, #61219, lsl #0
	movk x6, #37739, lsl #16
	movk x6, #6469, lsl #32
	movk x6, #8613, lsl #48
	movz x7, #3821, lsl #0
	movk x7, #20047, lsl #16
	movk x7, #25885, lsl #32
	movk x7, #48530, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	movz x6, #47238, lsl #0
	movk x6, #36783, lsl #16
	movk x6, #60284, lsl #32
	movk x6, #52767, lsl #48
	movz x7, #12350, lsl #0
	movk x7, #24540, lsl #16
	movk x7, #50526, lsl #32
	movk x7, #6667, lsl #48
	mov v18.d[0], x6
	mov v18.d[1], x7
	movz x6, #57766, lsl #0
	movk x6, #51769, lsl #16
	movk x6, #18389, lsl #32
	movk x6, #15709, lsl #48
	movz x7, #473, lsl #0
	movk x7, #54874, lsl #16
	movk x7, #22097, lsl #32
	movk x7, #19820, lsl #48
	mov v19.d[0], x6
	mov v19.d[1], x7
	movz x6, #3467, lsl #0
	movk x6, #26266, lsl #16
	movk x6, #52475, lsl #32
	movk x6, #11696, lsl #48
	movz x7, #4724, lsl #0
	movk x7, #8235, lsl #16
	movk x7, #45552, lsl #32
	movk x7, #39300, lsl #48
	mov v20.d[0], x6
	mov v20.d[1], x7
	movz x6, #19679, lsl #0
	movk x6, #49867, lsl #16
	movk x6, #32308, lsl #32
	movk x6, #1398, lsl #48
	movz x7, #46957, lsl #0
	movk x7, #12713, lsl #16
	movk x7, #6097, lsl #32
	movk x7, #55044, lsl #48
	mov v21.d[0], x6
	mov v21.d[1], x7
	movz x6, #22548, lsl #0
	movk x6, #24890, lsl #16
	movk x6, #7134, lsl #32
	movk x6, #7185, lsl #48
	movz x7, #3890, lsl #0
	movk x7, #5788, lsl #16
	movk x7, #6227, lsl #32
	movk x7, #8946, lsl #48
	mov v22.d[0], x6
	mov v22.d[1], x7
	movz x6, #17662, lsl #0
	movk x6, #45775, lsl #16
	movk x6, #46531, lsl #32
	movk x6, #37242, lsl #48
	movz x7, #2084, lsl #0
	movk x7, #43240, lsl #16
	movk x7, #64608, lsl #32
	movk x7, #20585, lsl #48
	mov v23.d[0], x6
	mov v23.d[1], x7
	movz x6, #53418, lsl #0
	movk x6, #32160, lsl #16
	movk x6, #35233, lsl #32
	movk x6, #38754, lsl #48
	movz x7, #23380, lsl #0
	movk x7, #38174, lsl #16
	movk x7, #65504, lsl #32
	movk x7, #53860, lsl #48
	mov v24.d[0], x6
	mov v24.d[1], x7
	movz x6, #50192, lsl #0
	movk x6, #18432, lsl #16
	movk x6, #63395, lsl #32
	movk x6, #56181, lsl #48
	movz x7, #906, lsl #0
	movk x7, #56038, lsl #16
	movk x7, #16137, lsl #32
	movk x7, #38109, lsl #48
	mov v25.d[0], x6
	mov v25.d[1], x7
	movz x6, #23687, lsl #0
	movk x6, #643, lsl #16
	movk x6, #19149, lsl #32
	movk x6, #13200, lsl #48
	movz x7, #26483, lsl #0
	movk x7, #62454, lsl #16
	movk x7, #32669, lsl #32
	movk x7, #58047, lsl #48
	mov v26.d[0], x6
	mov v26.d[1], x7
	movz x6, #39762, lsl #0
	movk x6, #9944, lsl #16
	movk x6, #14280, lsl #32
	movk x6, #15302, lsl #48
	movz x7, #38529, lsl #0
	movk x7, #19311, lsl #16
	movk x7, #48659, lsl #32
	movk x7, #11875, lsl #48
	mov v27.d[0], x6
	mov v27.d[1], x7
	movz x6, #31209, lsl #0
	movk x6, #36007, lsl #16
	movk x6, #28319, lsl #32
	movk x6, #36540, lsl #48
	movz x7, #62761, lsl #0
	movk x7, #46841, lsl #16
	movk x7, #64815, lsl #32
	movk x7, #22964, lsl #48
	mov v28.d[0], x6
	mov v28.d[1], x7
	movz x6, #39032, lsl #0
	movk x6, #27142, lsl #16
	movk x6, #18151, lsl #32
	movk x6, #47729, lsl #48
	movz x7, #9684, lsl #0
	movk x7, #17067, lsl #16
	movk x7, #41608, lsl #32
	movk x7, #64141, lsl #48
	mov v29.d[0], x6
	mov v29.d[1], x7
	movz x6, #1906, lsl #0
	movk x6, #21945, lsl #16
	movk x6, #61176, lsl #32
	movk x6, #2732, lsl #48
	movz x7, #18742, lsl #0
	movk x7, #26666, lsl #16
	movk x7, #14396, lsl #32
	movk x7, #42225, lsl #48
	mov v30.d[0], x6
	mov v30.d[1], x7
	movz x6, #10304, lsl #0
	movk x6, #31699, lsl #16
	movk x6, #51643, lsl #32
	movk x6, #49475, lsl #48
	movz x7, #58133, lsl #0
	movk x7, #62637, lsl #16
	movk x7, #51063, lsl #32
	movk x7, #40576, lsl #48
	mov v31.d[0], x6
	mov v31.d[1], x7
	movz w15, #64, lsl #0
	dup v4.16b, w15
	movz w15, #128, lsl #0
	dup v5.16b, w15
	movz w15, #192, lsl #0
	dup v6.16b, w15
	movz x0, #255, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65280, lsl #32
	movk x0, #65535, lsl #48
	movz x3, #65024, lsl #0
	movk x3, #254, lsl #32
	movz x4, #256, lsl #0
	movk x4, #1, lsl #32
	movz x9, #65535, lsl #0
	movk x9, #255, lsl #32
	movk x9, #65280, lsl #48
	movz x13, #0, lsl #0
	movk x13, #65024, lsl #16
	movk x13, #254, lsl #48
	movz x14, #0, lsl #0
	movk x14, #256, lsl #16
	movk x14, #1, lsl #48
	movz x15, #0, lsl #0
	movk x15, #127, lsl #16
	movk x15, #32512, lsl #32
	ldr x6, [x5, #80]
	rev x6, x6
	ldr x7, [x5, #88]
	rev x7, x7
	ldr x8, [x5, #96]
	rev x8, x8
	eor x6, x6, x8
	ldr x8, [x5, #104]
	rev x8, x8
	eor x7, x7, x8
	movz x8, #37003, lsl #0
	movk x8, #15308, lsl #16
	movk x8, #26239, lsl #32
	movk x8, #41118, lsl #48
	eor x10, x6, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x7, x7, x10
	movz x8, #29618, lsl #0
	movk x8, #19626, lsl #16
	movk x8, #59480, lsl #32
	movk x8, #46714, lsl #48
	eor x10, x7, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x6, x6, x10
	ldr x8, [x5, #80]
	rev x8, x8
	eor x6, x6, x8
	ldr x8, [x5, #88]
	rev x8, x8
	eor x7, x7, x8
	movz x8, #33470, lsl #0
	movk x8, #59727, lsl #16
	movk x8, #14127, lsl #32
	movk x8, #50927, lsl #48
	eor x10, x6, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x7, x7, x10
	movz x8, #28444, lsl #0
	movk x8, #61907, lsl #16
	movk x8, #21413, lsl #32
	movk x8, #21759, lsl #48
	eor x10, x7, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x6, x6, x10
	rev x8, x6
	str x8, [x5, #128]
	rev x8, x7
	str x8, [x5, #136]
	cbz x21, 24f
	ldr x8, [x5, #96]
	rev x8, x8
	eor x6, x6, x8
	ldr x8, [x5, #104]
	rev x8, x8
	eor x7, x7, x8
	movz x8, #11549, lsl #0
	movk x8, #56936, lsl #16
	movk x8, #10234, lsl #32
	movk x8, #4325, lsl #48
	eor x10, x6, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x7, x7, x10
	movz x8, #49661, lsl #0
	movk x8, #46054, lsl #16
	movk x8, #35010, lsl #32
	movk x8, #45142, lsl #48
	eor x10, x7, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x6, x6, x10
	rev x8, x6
	str x8, [x5, #144]
	rev x8, x7
	str x8, [x5, #152]
	ldr x6, [x5, #80]
	rev x6, x6
	ldr x7, [x5, #88]
	rev x7, x7
	ldr x8, [x5, #96]
	rev x8, x8
	ldr x9, [x5, #104]
	rev x9, x9
	ldr x10, [x5, #128]
	rev x10, x10
	ldr x11, [x5, #136]
	rev x11, x11
	ldr x12, [x5, #144]
	rev x12, x12
	ldr x13, [x5, #152]
	rev x13, x13
	add x21, x6, #0
	rev x21, x21
	str x21, [x2, #0]
	add x21, x7, #0
	rev x21, x21
	str x21, [x2, #8]
	add x21, x12, #0
	rev x21, x21
	str x21, [x2, #16]
	add x21, x13, #0
	rev x21, x21
	str x21, [x2, #24]
	lsl x21, x8, #15
	lsr x22, x9, #49
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #32]
	lsl x21, x9, #15
	lsr x22, x8, #49
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #40]
	lsl x21, x10, #15
	lsr x22, x11, #49
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #48]
	lsl x21, x11, #15
	lsr x22, x10, #49
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #56]
	lsl x21, x8, #30
	lsr x22, x9, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #64]
	lsl x21, x9, #30
	lsr x22, x8, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #72]
	lsl x21, x12, #30
	lsr x22, x13, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #80]
	lsl x21, x13, #30
	lsr x22, x12, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #88]
	lsl x21, x6, #45
	lsr x22, x7, #19
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #96]
	lsl x21, x7, #45
	lsr x22, x6, #19
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #104]
	lsl x21, x10, #45
	lsr x22, x11, #19
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #112]
	lsl x21, x11, #45
	lsr x22, x10, #19
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #120]
	lsl x21, x6, #60
	lsr x22, x7, #4
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #128]
	lsl x21, x7, #60
	lsr x22, x6, #4
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #136]
	lsl x21, x8, #60
	lsr x22, x9, #4
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #144]
	lsl x21, x9, #60
	lsr x22, x8, #4
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #152]
	lsl x21, x12, #60
	lsr x22, x13, #4
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #160]
	lsl x21, x13, #60
	lsr x22, x12, #4
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #168]
	lsl x21, x7, #13
	lsr x22, x6, #51
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #176]
	lsl x21, x6, #13
	lsr x22, x7, #51
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #184]
	lsl x21, x11, #13
	lsr x22, x10, #51
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #192]
	lsl x21, x10, #13
	lsr x22, x11, #51
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #200]
	lsl x21, x9, #30
	lsr x22, x8, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #208]
	lsl x21, x8, #30
	lsr x22, x9, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #216]
	lsl x21, x11, #30
	lsr x22, x10, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #224]
	lsl x21, x10, #30
	lsr x22, x11, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #232]
	lsl x21, x7, #47
	lsr x22, x6, #17
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #240]
	lsl x21, x6, #47
	lsr x22, x7, #17
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #248]
	lsl x21, x13, #47
	lsr x22, x12, #17
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #256]
	lsl x21, x12, #47
	lsr x22, x13, #17
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #264]
	b 25f
24:
	ldr x6, [x5, #80]
	rev x6, x6
	ldr x7, [x5, #88]
	rev x7, x7
	ldr x8, [x5, #96]
	rev x8, x8
	ldr x9, [x5, #104]
	rev x9, x9
	ldr x10, [x5, #128]
	rev x10, x10
	ldr x11, [x5, #136]
	rev x11, x11
	ldr x12, [x5, #144]
	rev x12, x12
	ldr x13, [x5, #152]
	rev x13, x13
	add x21, x6, #0
	rev x21, x21
	str x21, [x2, #0]
	add x21, x7, #0
	rev x21, x21
	str x21, [x2, #8]
	add x21, x10, #0
	rev x21, x21
	str x21, [x2, #16]
	add x21, x11, #0
	rev x21, x21
	str x21, [x2, #24]
	lsl x21, x6, #15
	lsr x22, x7, #49
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #32]
	lsl x21, x7, #15
	lsr x22, x6, #49
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #40]
	lsl x21, x10, #15
	lsr x22, x11, #49
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #48]
	lsl x21, x11, #15
	lsr x22, x10, #49
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #56]
	lsl x21, x10, #30
	lsr x22, x11, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #64]
	lsl x21, x11, #30
	lsr x22, x10, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #72]
	lsl x21, x6, #45
	lsr x22, x7, #19
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #80]
	lsl x21, x7, #45
	lsr x22, x6, #19
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #88]
	lsl x21, x10, #45
	lsr x22, x11, #19
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #96]
	lsl x21, x7, #60
	lsr x22, x6, #4
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #104]
	lsl x21, x10, #60
	lsr x22, x11, #4
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #112]
	lsl x21, x11, #60
	lsr x22, x10, #4
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #120]
	lsl x21, x7, #13
	lsr x22, x6, #51
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #128]
	lsl x21, x6, #13
	lsr x22, x7, #51
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #136]
	lsl x21, x7, #30
	lsr x22, x6, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #144]
	lsl x21, x6, #30
	lsr x22, x7, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #152]
	lsl x21, x11, #30
	lsr x22, x10, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #160]
	lsl x21, x10, #30
	lsr x22, x11, #34
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #168]
	lsl x21, x7, #47
	lsr x22, x6, #17
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #176]
	lsl x21, x6, #47
	lsr x22, x7, #17
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #184]
	lsl x21, x11, #47
	lsr x22, x10, #17
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #192]
	lsl x21, x10, #47
	lsr x22, x11, #17
	orr x21, x21, x22
	rev x21, x21
	str x21, [x2, #200]
25:
	ldr x19, [x5, #0]
	ldr x20, [x5, #8]
	ldr x21, [x5, #16]
	ldr x22, [x5, #24]
	ldr x23, [x5, #32]
	ldr x24, [x5, #40]
	ldr x25, [x5, #48]
	ldr x26, [x5, #56]
	ldr x27, [x5, #64]
	ldr x28, [x5, #72]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	add sp, sp, #160
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	ret
	.p2align 6

vg_camellia_ecb_encrypt:
	sub sp, sp, #3344
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #3248]
	str x20, [x5, #3256]
	str x21, [x5, #3264]
	str x22, [x5, #3272]
	str x23, [x5, #3280]
	str x24, [x5, #3288]
	str x25, [x5, #3296]
	str x26, [x5, #3304]
	str x27, [x5, #3312]
	str x28, [x5, #3320]
	add x23, x2, #0
	add x24, x3, #0
	dup v28.2d, x30
	dup v27.2d, x5
	dup v29.2d, x23
	dup v30.2d, x24
	dup v26.2d, x1
	movz x2, #0, lsl #0
	add x3, x5, #0
	movz x4, #406, lsl #0
	bl {vg_camellia_prepare_keys}
	umov x5, v27.d[0]
	umov x30, v28.d[0]
	umov x23, v29.d[0]
	umov x24, v30.d[0]
	umov x4, v26.d[0]
	cbz x24, 20f
21:
	lsr x13, x24, #3
	cbnz x13, 22f
	add x16, x24, #0
	b 23f
22:
	movz x16, #8, lsl #0
23:
	add x14, x5, #0
	add x14, x14, #3024
	add x15, x23, #0
	add x17, x16, #0
24:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 24b
	dup v28.2d, x30
	dup v27.2d, x5
	dup v29.2d, x23
	dup v30.2d, x24
	dup v26.2d, x4
	add x0, x4, #0
	add x1, x5, #0
	movz x2, #406, lsl #0
	bl {vg_camellia_crypt_prepared}
	umov x5, v27.d[0]
	umov x30, v28.d[0]
	umov x23, v29.d[0]
	umov x24, v30.d[0]
	umov x4, v26.d[0]
	lsr x13, x24, #3
	cbnz x13, 25f
	add x16, x24, #0
	b 26f
25:
	movz x16, #8, lsl #0
26:
	add x15, x5, #0
	add x15, x15, #3024
	add x14, x23, #0
	add x17, x16, #0
27:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 27b
	add x23, x14, #0
	sub x24, x24, x16
	cbnz x24, 21b
20:
	ldr x19, [x5, #3248]
	ldr x20, [x5, #3256]
	ldr x21, [x5, #3264]
	ldr x22, [x5, #3272]
	ldr x23, [x5, #3280]
	ldr x24, [x5, #3288]
	ldr x25, [x5, #3296]
	ldr x26, [x5, #3304]
	ldr x27, [x5, #3312]
	ldr x28, [x5, #3320]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1024
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1536
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #2048
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #2560
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #3072
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	add sp, sp, #3344
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ret
	.p2align 6

vg_camellia_ecb_decrypt:
	sub sp, sp, #3344
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #3248]
	str x20, [x5, #3256]
	str x21, [x5, #3264]
	str x22, [x5, #3272]
	str x23, [x5, #3280]
	str x24, [x5, #3288]
	str x25, [x5, #3296]
	str x26, [x5, #3304]
	str x27, [x5, #3312]
	str x28, [x5, #3320]
	add x23, x2, #0
	add x24, x3, #0
	dup v28.2d, x30
	dup v27.2d, x5
	dup v29.2d, x23
	dup v30.2d, x24
	dup v26.2d, x1
	movz x2, #1, lsl #0
	add x3, x5, #0
	movz x4, #406, lsl #0
	bl {vg_camellia_prepare_keys}
	umov x5, v27.d[0]
	umov x30, v28.d[0]
	umov x23, v29.d[0]
	umov x24, v30.d[0]
	umov x4, v26.d[0]
	cbz x24, 20f
21:
	lsr x13, x24, #3
	cbnz x13, 22f
	add x16, x24, #0
	b 23f
22:
	movz x16, #8, lsl #0
23:
	add x14, x5, #0
	add x14, x14, #3024
	add x15, x23, #0
	add x17, x16, #0
24:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 24b
	dup v28.2d, x30
	dup v27.2d, x5
	dup v29.2d, x23
	dup v30.2d, x24
	dup v26.2d, x4
	add x0, x4, #0
	add x1, x5, #0
	movz x2, #406, lsl #0
	bl {vg_camellia_crypt_prepared}
	umov x5, v27.d[0]
	umov x30, v28.d[0]
	umov x23, v29.d[0]
	umov x24, v30.d[0]
	umov x4, v26.d[0]
	lsr x13, x24, #3
	cbnz x13, 25f
	add x16, x24, #0
	b 26f
25:
	movz x16, #8, lsl #0
26:
	add x15, x5, #0
	add x15, x15, #3024
	add x14, x23, #0
	add x17, x16, #0
27:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 27b
	add x23, x14, #0
	sub x24, x24, x16
	cbnz x24, 21b
20:
	ldr x19, [x5, #3248]
	ldr x20, [x5, #3256]
	ldr x21, [x5, #3264]
	ldr x22, [x5, #3272]
	ldr x23, [x5, #3280]
	ldr x24, [x5, #3288]
	ldr x25, [x5, #3296]
	ldr x26, [x5, #3304]
	ldr x27, [x5, #3312]
	ldr x28, [x5, #3320]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1024
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1536
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #2048
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #2560
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #3072
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	add sp, sp, #3344
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ret
	.p2align 6

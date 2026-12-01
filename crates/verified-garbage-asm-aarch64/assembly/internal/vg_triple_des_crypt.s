// The functions of `src/internal/vg_triple_des_crypt.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_crypt:
	movz x7, #16, lsl #0
	movk x7, #4, lsl #48
	and x11, x5, x7
	movz x7, #0, lsl #0
	movk x7, #512, lsl #16
	ror x6, x5, #1
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #16, lsl #32
	ror x6, x5, #2
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #2048, lsl #0
	movk x7, #512, lsl #48
	ror x6, x5, #3
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #1024, lsl #32
	ror x6, x5, #6
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #2, lsl #16
	ror x6, x5, #7
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #8, lsl #0
	movk x7, #2, lsl #48
	ror x6, x5, #9
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #256, lsl #16
	movk x7, #256, lsl #48
	ror x6, x5, #10
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #8, lsl #32
	ror x6, x5, #11
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #1024, lsl #0
	ror x6, x5, #12
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #512, lsl #32
	ror x6, x5, #15
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #1, lsl #16
	movk x7, #1, lsl #48
	ror x6, x5, #16
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #4, lsl #0
	ror x6, x5, #18
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #4, lsl #32
	ror x6, x5, #20
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #512, lsl #0
	ror x6, x5, #21
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #2, lsl #0
	ror x6, x5, #27
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #2, lsl #32
	ror x6, x5, #29
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #256, lsl #0
	movk x7, #256, lsl #32
	ror x6, x5, #30
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #8192, lsl #16
	movk x7, #8192, lsl #48
	ror x6, x5, #31
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #1, lsl #0
	movk x7, #1, lsl #32
	ror x6, x5, #36
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #32, lsl #16
	movk x7, #32, lsl #48
	ror x6, x5, #37
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #4096, lsl #16
	ror x6, x5, #38
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #4096, lsl #48
	ror x6, x5, #40
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #8192, lsl #0
	movk x7, #8192, lsl #32
	ror x6, x5, #43
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #16, lsl #16
	ror x6, x5, #44
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #16, lsl #48
	ror x6, x5, #46
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #2048, lsl #16
	ror x6, x5, #47
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #2048, lsl #48
	ror x6, x5, #49
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #4096, lsl #32
	ror x6, x5, #52
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #8, lsl #16
	ror x6, x5, #53
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #8, lsl #48
	ror x6, x5, #55
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #1024, lsl #16
	ror x6, x5, #56
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #32, lsl #0
	movk x7, #32, lsl #32
	ror x6, x5, #57
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #4096, lsl #0
	movk x7, #1024, lsl #48
	ror x6, x5, #58
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #2048, lsl #32
	ror x6, x5, #61
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #0, lsl #0
	movk x7, #4, lsl #16
	ror x6, x5, #62
	and x6, x6, x7
	eor x11, x11, x6
	movz x7, #16, lsl #0
	movk x7, #4, lsl #48
	ror x12, x5, #1
	and x12, x12, x7
	movz x7, #0, lsl #0
	movk x7, #512, lsl #16
	ror x6, x5, #2
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #16, lsl #32
	ror x6, x5, #3
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #2048, lsl #0
	movk x7, #512, lsl #48
	ror x6, x5, #4
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #1024, lsl #32
	ror x6, x5, #7
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #2, lsl #16
	ror x6, x5, #8
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #8, lsl #0
	movk x7, #2, lsl #48
	ror x6, x5, #10
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #256, lsl #16
	movk x7, #256, lsl #48
	ror x6, x5, #11
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #8, lsl #32
	ror x6, x5, #12
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #1024, lsl #0
	ror x6, x5, #13
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #512, lsl #32
	ror x6, x5, #16
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #1, lsl #16
	movk x7, #1, lsl #48
	ror x6, x5, #17
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #4, lsl #0
	ror x6, x5, #19
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #4, lsl #32
	ror x6, x5, #21
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #512, lsl #0
	ror x6, x5, #22
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #2, lsl #0
	ror x6, x5, #28
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #2, lsl #32
	ror x6, x5, #30
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #256, lsl #0
	movk x7, #256, lsl #32
	ror x6, x5, #31
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #8192, lsl #16
	movk x7, #8192, lsl #48
	ror x6, x5, #32
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #1, lsl #0
	movk x7, #1, lsl #32
	ror x6, x5, #37
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #32, lsl #16
	movk x7, #32, lsl #48
	ror x6, x5, #38
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #4096, lsl #16
	ror x6, x5, #39
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #4096, lsl #48
	ror x6, x5, #41
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #8192, lsl #0
	movk x7, #8192, lsl #32
	ror x6, x5, #44
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #16, lsl #16
	ror x6, x5, #45
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #16, lsl #48
	ror x6, x5, #47
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #2048, lsl #16
	ror x6, x5, #48
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #2048, lsl #48
	ror x6, x5, #50
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #4096, lsl #32
	ror x6, x5, #53
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #8, lsl #16
	ror x6, x5, #54
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #8, lsl #48
	ror x6, x5, #56
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #1024, lsl #16
	ror x6, x5, #57
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #32, lsl #0
	movk x7, #32, lsl #32
	ror x6, x5, #58
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #4096, lsl #0
	movk x7, #1024, lsl #48
	ror x6, x5, #59
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #2048, lsl #32
	ror x6, x5, #62
	and x6, x6, x7
	eor x12, x12, x6
	movz x7, #0, lsl #0
	movk x7, #4, lsl #16
	ror x6, x5, #63
	and x6, x6, x7
	eor x12, x12, x6
	movz x14, #3, lsl #0
20:
	movz x16, #8, lsl #0
21:
	ldr x5, [x10, #0]
	add x10, x10, x13
	eor x5, x5, x12
	mov v0.d[0], x5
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
	umov x5, v0.d[0]
	ror x6, x5, #6
	and x6, x6, x19
	ror x7, x5, #10
	and x7, x7, x20
	eor x6, x6, x7
	ror x7, x5, #18
	and x7, x7, x21
	eor x6, x6, x7
	ror x7, x5, #22
	and x7, x7, x22
	eor x6, x6, x7
	ror x9, x5, #23
	and x9, x9, x23
	ror x7, x5, #29
	and x7, x7, x24
	eor x9, x9, x7
	ror x7, x5, #34
	and x7, x7, x25
	eor x9, x9, x7
	ror x7, x5, #38
	and x7, x7, x26
	eor x9, x9, x7
	ror x17, x5, #46
	and x17, x17, x27
	ror x7, x5, #50
	and x7, x7, x0
	eor x17, x17, x7
	ror x7, x5, #58
	and x7, x7, x8
	eor x17, x17, x7
	eor x11, x11, x6
	eor x9, x9, x17
	eor x11, x11, x9
	ldr x5, [x10, #0]
	add x10, x10, x13
	eor x5, x5, x11
	mov v0.d[0], x5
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
	umov x5, v0.d[0]
	ror x6, x5, #6
	and x6, x6, x19
	ror x7, x5, #10
	and x7, x7, x20
	eor x6, x6, x7
	ror x7, x5, #18
	and x7, x7, x21
	eor x6, x6, x7
	ror x7, x5, #22
	and x7, x7, x22
	eor x6, x6, x7
	ror x9, x5, #23
	and x9, x9, x23
	ror x7, x5, #29
	and x7, x7, x24
	eor x9, x9, x7
	ror x7, x5, #34
	and x7, x7, x25
	eor x9, x9, x7
	ror x7, x5, #38
	and x7, x7, x26
	eor x9, x9, x7
	ror x17, x5, #46
	and x17, x17, x27
	ror x7, x5, #50
	and x7, x7, x0
	eor x17, x17, x7
	ror x7, x5, #58
	and x7, x7, x8
	eor x17, x17, x7
	eor x12, x12, x6
	eor x9, x9, x17
	eor x12, x12, x9
	sub x16, x16, #1
	cbnz x16, 21b
	sub x10, x15, x10
	add x10, x10, x15
	add x10, x10, #376
	movz x5, #0, lsl #0
	sub x13, x5, x13
	add x5, x11, #0
	add x11, x12, #0
	add x12, x5, #0
	sub x14, x14, #1
	cbnz x14, 20b
	movz x7, #16, lsl #0
	movk x7, #4, lsl #48
	and x5, x11, x7
	movz x7, #0, lsl #0
	movk x7, #1, lsl #16
	ror x6, x11, #2
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #256, lsl #32
	ror x6, x11, #3
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #64, lsl #0
	movk x7, #16, lsl #48
	ror x6, x11, #6
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #16384, lsl #48
	ror x6, x11, #7
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #4, lsl #16
	ror x6, x11, #8
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #1024, lsl #32
	ror x6, x11, #9
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #256, lsl #0
	ror x6, x11, #11
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #4096, lsl #32
	ror x6, x11, #15
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #1024, lsl #0
	ror x6, x11, #17
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #1, lsl #0
	ror x6, x11, #20
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #256, lsl #48
	ror x6, x11, #21
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #4, lsl #0
	ror x6, x11, #26
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #1024, lsl #48
	ror x6, x11, #27
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #16, lsl #32
	ror x6, x11, #28
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #4096, lsl #48
	ror x6, x11, #33
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #64, lsl #32
	ror x6, x11, #34
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #4096, lsl #16
	ror x6, x11, #37
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #16384, lsl #16
	ror x6, x11, #43
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #64, lsl #48
	ror x6, x11, #44
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #16, lsl #16
	ror x6, x11, #46
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #1, lsl #32
	ror x6, x11, #48
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #64, lsl #16
	ror x6, x11, #52
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #16384, lsl #32
	ror x6, x11, #53
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #4, lsl #32
	ror x6, x11, #54
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #4096, lsl #0
	ror x6, x11, #55
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #256, lsl #16
	ror x6, x11, #57
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #1, lsl #48
	ror x6, x11, #58
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #16384, lsl #0
	ror x6, x11, #61
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #1024, lsl #16
	ror x6, x11, #63
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #2, lsl #16
	ror x6, x12, #1
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #512, lsl #32
	ror x6, x12, #2
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #128, lsl #0
	movk x7, #32, lsl #48
	ror x6, x12, #5
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #32768, lsl #48
	ror x6, x12, #6
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #8, lsl #16
	ror x6, x12, #7
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #2048, lsl #32
	ror x6, x12, #8
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #512, lsl #0
	ror x6, x12, #10
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #8192, lsl #32
	ror x6, x12, #14
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #2048, lsl #0
	ror x6, x12, #16
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #2, lsl #0
	ror x6, x12, #19
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #512, lsl #48
	ror x6, x12, #20
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #8, lsl #0
	ror x6, x12, #25
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #2048, lsl #48
	ror x6, x12, #26
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #32, lsl #32
	ror x6, x12, #27
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #8192, lsl #48
	ror x6, x12, #32
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #128, lsl #32
	ror x6, x12, #33
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #8192, lsl #16
	ror x6, x12, #36
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #32768, lsl #16
	ror x6, x12, #42
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #128, lsl #48
	ror x6, x12, #43
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #32, lsl #16
	ror x6, x12, #45
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #2, lsl #32
	ror x6, x12, #47
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #128, lsl #16
	ror x6, x12, #51
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #32768, lsl #32
	ror x6, x12, #52
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #8, lsl #32
	ror x6, x12, #53
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #8192, lsl #0
	ror x6, x12, #54
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #512, lsl #16
	ror x6, x12, #56
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #2, lsl #48
	ror x6, x12, #57
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #32768, lsl #0
	ror x6, x12, #60
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #0, lsl #0
	movk x7, #2048, lsl #16
	ror x6, x12, #62
	and x6, x6, x7
	eor x5, x5, x6
	movz x7, #32, lsl #0
	movk x7, #8, lsl #48
	ror x6, x12, #63
	and x6, x6, x7
	eor x5, x5, x6
	ret
	.p2align 6

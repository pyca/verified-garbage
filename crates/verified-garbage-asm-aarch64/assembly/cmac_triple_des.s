// The functions of `src/cmac_triple_des.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cmac_triple_des_stream_init:
	sub sp, sp, #640
	add x3, sp, #0
	movz x9, #0, lsl #0
	str x9, [x0, #400]
	add x9, x0, #0
	add x0, x1, #0
	add x1, x2, #0
	add x2, x9, #0
	add x15, x3, #0
	ldr x5, [x0, #0]
	rev x5, x5
	str x5, [x15, #48]
	ldr x5, [x0, #8]
	rev x5, x5
	str x5, [x15, #56]
	sub x9, x1, #16
	cbz x9, 20f
	ldr x5, [x0, #16]
	b 21f
20:
	ldr x5, [x0, #0]
21:
	rev x5, x5
	str x5, [x15, #64]
	add x4, x15, #48
	movz x3, #3, lsl #0
22:
	ldr x5, [x4, #0]
	movz x11, #4, lsl #0
	movk x11, #2, lsl #16
	and x6, x5, x11
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	ror x7, x5, #1
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #4
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #5
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32769, lsl #32
	ror x7, x5, #7
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	movk x11, #8, lsl #16
	movk x11, #32, lsl #32
	ror x7, x5, #8
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #11
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #14
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #17
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #18
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #21
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #24
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #26
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16640, lsl #32
	ror x7, x5, #31
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1025, lsl #0
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #32
	ror x7, x5, #36
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #128, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #44
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #46
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #49
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #53
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	movk x11, #512, lsl #32
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #59
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #63
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #0]
	movz x11, #2048, lsl #0
	and x6, x5, x11
	movz x11, #256, lsl #0
	ror x7, x5, #1
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #3
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	ror x7, x5, #5
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #7
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #8
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32769, lsl #32
	ror x7, x5, #15
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	movk x11, #8, lsl #16
	movk x11, #32, lsl #32
	ror x7, x5, #16
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #21
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #25
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #26
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #27
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #30
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	ror x7, x5, #31
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #36
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16640, lsl #32
	ror x7, x5, #39
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1025, lsl #0
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #44
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #46
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #128, lsl #0
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #58
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	movk x11, #512, lsl #32
	ror x7, x5, #62
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #8]
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	and x6, x5, x11
	movz x11, #128, lsl #0
	ror x7, x5, #3
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #7
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #9
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #10
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	movk x11, #512, lsl #32
	ror x7, x5, #14
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #16
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	ror x7, x5, #17
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	ror x7, x5, #21
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #24
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	ror x7, x5, #26
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	movk x11, #1024, lsl #32
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #32
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #32
	ror x7, x5, #30
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #33, lsl #32
	ror x7, x5, #31
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	movk x11, #8, lsl #16
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #37
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #520, lsl #0
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #640, lsl #16
	ror x7, x5, #44
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #46
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	movk x11, #4096, lsl #32
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #49
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #53
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16640, lsl #32
	ror x7, x5, #55
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #58
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #59
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #63
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #16]
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	and x6, x5, x11
	movz x11, #8192, lsl #0
	ror x7, x5, #5
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16640, lsl #32
	ror x7, x5, #7
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #10
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #11
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #15
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #16
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #16
	ror x7, x5, #17
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #128, lsl #0
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #24
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #26
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #32
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #30
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #6144, lsl #0
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #36
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	ror x7, x5, #37
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #39
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #44
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #45
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32769, lsl #32
	ror x7, x5, #46
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #32
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #58
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #59
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #640, lsl #16
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #62
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #24]
	movz x11, #2, lsl #0
	ror x6, x5, #1
	and x6, x6, x11
	movz x11, #32768, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #2
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #3
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #6
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #8
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #10
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #11
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #640, lsl #16
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #14
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #16
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #21
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	movk x11, #16384, lsl #32
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #32
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #26
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	movk x11, #2048, lsl #32
	ror x7, x5, #27
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #31
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #16
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #32
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #128, lsl #0
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #48, lsl #0
	ror x7, x5, #39
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #32
	ror x7, x5, #45
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #6144, lsl #0
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	ror x7, x5, #49
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #52
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	ror x7, x5, #55
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32769, lsl #32
	ror x7, x5, #62
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #32]
	movz x11, #256, lsl #0
	ror x6, x5, #2
	and x6, x6, x11
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #3
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #4
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #6
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	ror x7, x5, #7
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #9
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32769, lsl #32
	ror x7, x5, #14
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	ror x7, x5, #17
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #18
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #24
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #26
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #27
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #640, lsl #16
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #37
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	movk x11, #16640, lsl #32
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #43
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #16
	ror x7, x5, #46
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #32
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #128, lsl #0
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #53
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #48, lsl #0
	ror x7, x5, #55
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #512, lsl #32
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #63
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #40]
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	and x6, x5, x11
	movz x11, #0, lsl #0
	movk x11, #32, lsl #32
	ror x7, x5, #2
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #160, lsl #0
	ror x7, x5, #4
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #5
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #8
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #9
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #128, lsl #16
	movk x11, #512, lsl #32
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #15
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	ror x7, x5, #18
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #20
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #2, lsl #16
	movk x11, #16384, lsl #32
	ror x7, x5, #25
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #32
	ror x7, x5, #27
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #32
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	movk x11, #32768, lsl #32
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #32
	ror x7, x5, #30
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #39
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #513, lsl #16
	ror x7, x5, #43
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #45
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #49
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #53
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	movk x11, #256, lsl #32
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	ror x7, x5, #58
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #59
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #16
	ror x7, x5, #62
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #63
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #48]
	movz x11, #16384, lsl #0
	ror x6, x5, #3
	and x6, x6, x11
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #5
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	movk x11, #256, lsl #32
	ror x7, x5, #6
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #9
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #11
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #16
	ror x7, x5, #14
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16384, lsl #16
	ror x7, x5, #15
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #16
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #32
	ror x7, x5, #18
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #160, lsl #0
	ror x7, x5, #20
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #21
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #25
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #27
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	movk x11, #512, lsl #32
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #31
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	ror x7, x5, #39
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #2, lsl #16
	movk x11, #16384, lsl #32
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #43
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32769, lsl #32
	ror x7, x5, #45
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #46
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	ror x7, x5, #49
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #16
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #52
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #55
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #59
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #62
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #63
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #56]
	movz x11, #0, lsl #0
	movk x11, #512, lsl #16
	ror x6, x5, #3
	and x6, x6, x11
	movz x11, #2048, lsl #0
	ror x7, x5, #6
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #7
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	ror x7, x5, #11
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	movk x11, #256, lsl #32
	ror x7, x5, #14
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #17
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #20
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #16
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16384, lsl #16
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	movk x11, #32768, lsl #32
	ror x7, x5, #24
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #32
	ror x7, x5, #26
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #160, lsl #0
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #31
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	movk x11, #512, lsl #32
	ror x7, x5, #36
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #37
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #39
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #43
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #45
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #16384, lsl #32
	ror x7, x5, #49
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #32
	ror x7, x5, #53
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #16
	ror x7, x5, #58
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #59
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #63
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #64]
	movz x11, #1024, lsl #0
	and x6, x5, x11
	movz x11, #0, lsl #0
	movk x11, #16384, lsl #32
	ror x7, x5, #1
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #2
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #32
	ror x7, x5, #3
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #32
	ror x7, x5, #5
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #6
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	movk x11, #8192, lsl #16
	ror x7, x5, #10
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #11
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #15
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #24
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	ror x7, x5, #27
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #260, lsl #32
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #30
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #2048, lsl #32
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	movk x11, #2048, lsl #16
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #36
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16392, lsl #16
	movk x11, #2, lsl #32
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	movk x11, #32768, lsl #32
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #32
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #160, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #44
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #49
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #32
	ror x7, x5, #52
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #58
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #59
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #72]
	movz x11, #512, lsl #0
	and x6, x5, x11
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #1
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #2
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #32
	ror x7, x5, #4
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #6
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #8
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #10
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #11
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	ror x7, x5, #16
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16384, lsl #32
	ror x7, x5, #17
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #18
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #32
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #32
	ror x7, x5, #21
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	movk x11, #8192, lsl #16
	ror x7, x5, #26
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #27
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #144, lsl #0
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #30
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #31
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	ror x7, x5, #43
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #44
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #32
	ror x7, x5, #45
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #46
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #52
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16384, lsl #16
	movk x11, #2, lsl #32
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #16
	ror x7, x5, #55
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #32
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	movk x11, #32, lsl #32
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #80]
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	and x6, x5, x11
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #2
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #5
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #32
	ror x7, x5, #6
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #16
	ror x7, x5, #7
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #32
	ror x7, x5, #8
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	movk x11, #32, lsl #32
	ror x7, x5, #9
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #16
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #17
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #18
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #32
	ror x7, x5, #20
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #24
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #25
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #27
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #31
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	movk x11, #16384, lsl #32
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #16
	movk x11, #1024, lsl #32
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	movk x11, #1, lsl #32
	ror x7, x5, #36
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #43
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #144, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #45
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #46
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #53
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #54
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #55
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #32
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	ror x7, x5, #63
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #88]
	movz x11, #8, lsl #0
	and x6, x5, x11
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #2
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #3
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #5
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #6
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #7
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #32
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	ror x7, x5, #15
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #18
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #21
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #32
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #40, lsl #16
	movk x11, #32768, lsl #32
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	movk x11, #32, lsl #32
	ror x7, x5, #25
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	movk x11, #64, lsl #32
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #32
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #39
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	ror x7, x5, #43
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #44
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1024, lsl #0
	movk x11, #16384, lsl #32
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #32
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1, lsl #0
	movk x11, #1, lsl #32
	ror x7, x5, #52
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #130, lsl #0
	ror x7, x5, #58
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #62
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #96]
	movz x11, #0, lsl #0
	movk x11, #16384, lsl #32
	and x6, x5, x11
	movz x11, #1025, lsl #0
	ror x7, x5, #1
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #3
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #9
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #128, lsl #0
	ror x7, x5, #10
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #14
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #16
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #18
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	ror x7, x5, #21
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #22
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16640, lsl #0
	movk x11, #260, lsl #32
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	ror x7, x5, #31
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #32
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #35
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #37
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #40, lsl #16
	movk x11, #32769, lsl #32
	ror x7, x5, #39
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #32
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #43
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	ror x7, x5, #45
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #49
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #50
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #16
	movk x11, #512, lsl #32
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #53
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #55
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #58
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #104]
	movz x11, #512, lsl #0
	movk x11, #64, lsl #32
	ror x6, x5, #1
	and x6, x6, x11
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #2
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #3
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #5
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #7
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #9
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #10
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #12
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16384, lsl #32
	ror x7, x5, #16
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1025, lsl #0
	ror x7, x5, #17
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #19
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #25
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #128, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #26
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #29
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #30
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #32
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32784, lsl #16
	ror x7, x5, #37
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #32
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #39
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #43
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16640, lsl #0
	movk x11, #256, lsl #32
	ror x7, x5, #44
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #48
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	movk x11, #2048, lsl #32
	ror x7, x5, #49
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #52
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #53
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32769, lsl #32
	ror x7, x5, #55
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #16
	movk x11, #32, lsl #32
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #59
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	ror x7, x5, #62
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #112]
	movz x11, #2, lsl #0
	movk x11, #8, lsl #16
	movk x11, #32, lsl #32
	and x6, x5, x11
	movz x11, #0, lsl #0
	movk x11, #1024, lsl #16
	ror x7, x5, #3
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32, lsl #0
	ror x7, x5, #6
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #512, lsl #0
	movk x11, #64, lsl #32
	ror x7, x5, #9
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1, lsl #16
	ror x7, x5, #10
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #128, lsl #16
	ror x7, x5, #11
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #512, lsl #16
	ror x7, x5, #13
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4096, lsl #0
	movk x11, #128, lsl #32
	ror x7, x5, #15
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #32
	ror x7, x5, #17
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8, lsl #32
	ror x7, x5, #18
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8192, lsl #0
	ror x7, x5, #20
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16384, lsl #32
	ror x7, x5, #23
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #1025, lsl #0
	ror x7, x5, #25
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4096, lsl #16
	ror x7, x5, #27
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #32
	ror x7, x5, #28
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #64, lsl #0
	ror x7, x5, #30
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #24576, lsl #16
	ror x7, x5, #33
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #128, lsl #0
	movk x11, #4, lsl #16
	ror x7, x5, #34
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #32768, lsl #0
	ror x7, x5, #36
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #64, lsl #16
	ror x7, x5, #37
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16, lsl #0
	ror x7, x5, #38
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #8, lsl #0
	ror x7, x5, #40
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #8192, lsl #32
	ror x7, x5, #41
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #32
	ror x7, x5, #42
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32768, lsl #16
	ror x7, x5, #45
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #16, lsl #16
	movk x11, #512, lsl #32
	ror x7, x5, #46
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #2048, lsl #0
	ror x7, x5, #47
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #4, lsl #32
	ror x7, x5, #51
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #256, lsl #0
	movk x11, #256, lsl #32
	ror x7, x5, #52
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #16384, lsl #0
	ror x7, x5, #53
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #4, lsl #0
	movk x11, #256, lsl #16
	ror x7, x5, #55
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2, lsl #16
	ror x7, x5, #56
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #2048, lsl #16
	ror x7, x5, #57
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32, lsl #16
	ror x7, x5, #60
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #1026, lsl #32
	ror x7, x5, #61
	and x7, x7, x11
	eor x6, x6, x7
	movz x11, #0, lsl #0
	movk x11, #32769, lsl #32
	ror x7, x5, #63
	and x7, x7, x11
	eor x6, x6, x7
	str x6, [x2, #120]
	add x2, x2, #128
	add x4, x4, #8
	sub x3, x3, #1
	cbnz x3, 22b
	sub x14, x2, #384
	movz x5, #0, lsl #0
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
	lsr x6, x5, #63
	movz x7, #0, lsl #0
	sub x7, x7, x6
	movz x11, #27, lsl #0
	and x7, x7, x11
	add x5, x5, x5
	eor x5, x5, x7
	rev x6, x5
	str x6, [x2, #0]
	lsr x6, x5, #63
	movz x7, #0, lsl #0
	sub x7, x7, x6
	movz x11, #27, lsl #0
	and x7, x7, x11
	add x5, x5, x5
	eor x5, x5, x7
	rev x6, x5
	str x6, [x2, #8]
	add sp, sp, #640
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #640
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #10, lsl #0
23:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 23b
	add sp, sp, #640
	ret
	.p2align 6

vg_cmac_triple_des_absorb:
	sub sp, sp, #688
	add x4, sp, #0
	str x19, [x4, #640]
	str x20, [x4, #648]
	str x21, [x4, #656]
	str x22, [x4, #664]
	str x23, [x4, #672]
	add x19, x0, #0
	add x21, x2, #0
	add x22, x3, #0
	add x23, x4, #0
	cbz x1, 20f
	sub x9, x1, #1
	movz x10, #7, lsl #0
	and x9, x9, x10
	add x9, x9, #1
	b 21f
20:
	movz x9, #0, lsl #0
21:
	lsr x10, x22, #3
	cbz x10, 22f
	movz x10, #8, lsl #0
	b 23f
22:
	add x10, x22, #0
23:
	movz x8, #8, lsl #0
	sub x8, x8, x9
	sub x11, x10, x8
	lsr x11, x11, #63
	cbz x11, 24f
	add x8, x10, #0
24:
	add x10, x8, #0
	add x6, x19, x9
	add x6, x6, #408
	add x7, x21, #0
	cbz x8, 25f
26:
	ldrb w9, [x7, #0]
	strb w9, [x6, #0]
	add x7, x7, #1
	add x6, x6, #1
	sub x8, x8, #1
	cbnz x8, 26b
25:
	add x21, x21, x10
	sub x22, x22, x10
	movz x3, #0, lsl #0
	cbz x22, 27f
	movz x3, #1, lsl #0
27:
	add x0, x19, #0
	add x1, x19, #400
	add x2, x19, #408
	add x4, x23, #0
	add x14, x0, #0
	add x15, x4, #0
	cbz x3, 28f
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
29:
	ldr x5, [x1, #0]
	ldr x6, [x2, #0]
	eor x5, x5, x6
	rev x5, x5
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	rev x5, x5
	str x5, [x1, #0]
	add x2, x2, #8
	sub x3, x3, #1
	cbnz x3, 29b
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
28:
	movz x20, #0, lsl #0
	cbz x22, 210f
	sub x20, x22, #1
	movz x9, #7, lsl #0
	and x9, x20, x9
	sub x20, x20, x9
210:
	lsr x3, x20, #3
	add x0, x19, #0
	add x1, x19, #400
	add x2, x21, #0
	add x4, x23, #0
	add x14, x0, #0
	add x15, x4, #0
	cbz x3, 211f
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
212:
	ldr x5, [x1, #0]
	ldr x6, [x2, #0]
	eor x5, x5, x6
	rev x5, x5
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	rev x5, x5
	str x5, [x1, #0]
	add x2, x2, #8
	sub x3, x3, #1
	cbnz x3, 212b
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
211:
	add x21, x21, x20
	sub x22, x22, x20
	add x6, x19, #408
	add x7, x21, #0
	add x8, x22, #0
	cbz x8, 213f
214:
	ldrb w9, [x7, #0]
	strb w9, [x6, #0]
	add x7, x7, #1
	add x6, x6, #1
	sub x8, x8, #1
	cbnz x8, 214b
213:
	ldr x19, [x23, #640]
	ldr x20, [x23, #648]
	ldr x21, [x23, #656]
	ldr x22, [x23, #664]
	ldr x23, [x23, #672]
	add sp, sp, #688
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #688
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #10, lsl #0
215:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 215b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #688
	ret
	.p2align 6

vg_cmac_triple_des_finish:
	sub sp, sp, #640
	add x3, sp, #0
	ldr x9, [x0, #400]
	str x9, [x2, #0]
	add x4, x3, #0
	add x3, x1, #0
	add x1, x2, #0
	add x2, x0, #408
	cbz x3, 20f
	sub x3, x3, #1
	movz x9, #7, lsl #0
	and x3, x3, x9
	add x3, x3, #1
20:
	add x14, x0, #0
	add x15, x4, #0
	sub x9, x3, #8
	cbz x9, 21f
	movz x5, #0, lsl #0
	str x5, [x15, #48]
	add x6, x15, #48
	add x7, x2, #0
	add x8, x3, #0
	cbz x3, 23f
24:
	ldrb w9, [x7, #0]
	strb w9, [x6, #0]
	add x7, x7, #1
	add x6, x6, #1
	sub x8, x8, #1
	cbnz x8, 24b
23:
	movz x9, #128, lsl #0
	strb w9, [x6, #0]
	ldr x5, [x15, #48]
	ldr x6, [x0, #392]
	eor x5, x5, x6
	b 22f
21:
	ldr x5, [x2, #0]
	ldr x6, [x0, #384]
	eor x5, x5, x6
22:
	ldr x6, [x1, #0]
	eor x5, x5, x6
	rev x5, x5
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
	rev x5, x5
	str x5, [x1, #0]
	add sp, sp, #640
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #640
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #10, lsl #0
25:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 25b
	add sp, sp, #640
	ret
	.p2align 6

// The functions of `src/idea.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_expand_key:
	ldr x9, [x0, #0]
	ror x9, x9, #8
	movz x10, #255, lsl #0
	movk x10, #255, lsl #16
	movk x10, #255, lsl #32
	movk x10, #255, lsl #48
	and x11, x9, x10
	ldr x9, [x0, #0]
	ror x9, x9, #56
	movz x10, #65280, lsl #0
	movk x10, #65280, lsl #16
	movk x10, #65280, lsl #32
	movk x10, #65280, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #0]
	ldr x9, [x0, #8]
	ror x9, x9, #8
	movz x10, #255, lsl #0
	movk x10, #255, lsl #16
	movk x10, #255, lsl #32
	movk x10, #255, lsl #48
	and x11, x9, x10
	ldr x9, [x0, #8]
	ror x9, x9, #56
	movz x10, #65280, lsl #0
	movk x10, #65280, lsl #16
	movk x10, #65280, lsl #32
	movk x10, #65280, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #8]
	ldr x9, [x0, #0]
	ror x9, x9, #47
	movz x10, #1, lsl #0
	movk x10, #1, lsl #16
	and x11, x9, x10
	ldr x9, [x0, #0]
	ror x9, x9, #31
	movz x10, #510, lsl #0
	movk x10, #510, lsl #16
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #15
	movz x10, #65024, lsl #0
	movk x10, #65024, lsl #16
	movk x10, #65024, lsl #32
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #47
	movz x10, #0, lsl #0
	movk x10, #1, lsl #32
	movk x10, #1, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #31
	movz x10, #0, lsl #0
	movk x10, #510, lsl #32
	movk x10, #510, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #15
	movz x10, #0, lsl #0
	movk x10, #65024, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #16]
	ldr x9, [x0, #8]
	ror x9, x9, #47
	movz x10, #1, lsl #0
	movk x10, #1, lsl #16
	and x11, x9, x10
	ldr x9, [x0, #8]
	ror x9, x9, #31
	movz x10, #510, lsl #0
	movk x10, #510, lsl #16
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #15
	movz x10, #65024, lsl #0
	movk x10, #65024, lsl #16
	movk x10, #65024, lsl #32
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #47
	movz x10, #0, lsl #0
	movk x10, #1, lsl #32
	movk x10, #1, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #31
	movz x10, #0, lsl #0
	movk x10, #510, lsl #32
	movk x10, #510, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #15
	movz x10, #0, lsl #0
	movk x10, #65024, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #24]
	ldr x9, [x0, #8]
	ror x9, x9, #6
	movz x10, #3, lsl #0
	movk x10, #3, lsl #16
	movk x10, #3, lsl #32
	movk x10, #3, lsl #48
	and x11, x9, x10
	ldr x9, [x0, #0]
	ror x9, x9, #54
	movz x10, #1020, lsl #0
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #38
	movz x10, #64512, lsl #0
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #54
	movz x10, #0, lsl #0
	movk x10, #1020, lsl #16
	movk x10, #1020, lsl #32
	movk x10, #1020, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #38
	movz x10, #0, lsl #0
	movk x10, #64512, lsl #16
	movk x10, #64512, lsl #32
	movk x10, #64512, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #32]
	ldr x9, [x0, #0]
	ror x9, x9, #6
	movz x10, #3, lsl #0
	movk x10, #3, lsl #16
	movk x10, #3, lsl #32
	movk x10, #3, lsl #48
	and x11, x9, x10
	ldr x9, [x0, #8]
	ror x9, x9, #54
	movz x10, #1020, lsl #0
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #38
	movz x10, #64512, lsl #0
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #54
	movz x10, #0, lsl #0
	movk x10, #1020, lsl #16
	movk x10, #1020, lsl #32
	movk x10, #1020, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #38
	movz x10, #0, lsl #0
	movk x10, #64512, lsl #16
	movk x10, #64512, lsl #32
	movk x10, #64512, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #40]
	ldr x9, [x0, #8]
	ror x9, x9, #29
	movz x10, #7, lsl #0
	movk x10, #7, lsl #16
	movk x10, #7, lsl #32
	and x11, x9, x10
	ldr x9, [x0, #8]
	ror x9, x9, #13
	movz x10, #2040, lsl #0
	movk x10, #2040, lsl #16
	movk x10, #2040, lsl #32
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #61
	movz x10, #63488, lsl #0
	movk x10, #63488, lsl #16
	movk x10, #63488, lsl #32
	movk x10, #63488, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #29
	movz x10, #0, lsl #0
	movk x10, #7, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #13
	movz x10, #0, lsl #0
	movk x10, #2040, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #48]
	ldr x9, [x0, #0]
	ror x9, x9, #29
	movz x10, #7, lsl #0
	movk x10, #7, lsl #16
	movk x10, #7, lsl #32
	and x11, x9, x10
	ldr x9, [x0, #0]
	ror x9, x9, #13
	movz x10, #2040, lsl #0
	movk x10, #2040, lsl #16
	movk x10, #2040, lsl #32
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #61
	movz x10, #63488, lsl #0
	movk x10, #63488, lsl #16
	movk x10, #63488, lsl #32
	movk x10, #63488, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #29
	movz x10, #0, lsl #0
	movk x10, #7, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #13
	movz x10, #0, lsl #0
	movk x10, #2040, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #56]
	ldr x9, [x0, #8]
	ror x9, x9, #52
	movz x10, #15, lsl #0
	and x11, x9, x10
	ldr x9, [x0, #8]
	ror x9, x9, #36
	movz x10, #4080, lsl #0
	movk x10, #4080, lsl #16
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #20
	movz x10, #61440, lsl #0
	movk x10, #61440, lsl #16
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #52
	movz x10, #0, lsl #0
	movk x10, #15, lsl #16
	movk x10, #15, lsl #32
	movk x10, #15, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #36
	movz x10, #0, lsl #0
	movk x10, #4080, lsl #32
	movk x10, #4080, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #20
	movz x10, #0, lsl #0
	movk x10, #61440, lsl #32
	movk x10, #61440, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #64]
	ldr x9, [x0, #0]
	ror x9, x9, #52
	movz x10, #15, lsl #0
	and x11, x9, x10
	ldr x9, [x0, #0]
	ror x9, x9, #36
	movz x10, #4080, lsl #0
	movk x10, #4080, lsl #16
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #20
	movz x10, #61440, lsl #0
	movk x10, #61440, lsl #16
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #52
	movz x10, #0, lsl #0
	movk x10, #15, lsl #16
	movk x10, #15, lsl #32
	movk x10, #15, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #36
	movz x10, #0, lsl #0
	movk x10, #4080, lsl #32
	movk x10, #4080, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #20
	movz x10, #0, lsl #0
	movk x10, #61440, lsl #32
	movk x10, #61440, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #72]
	ldr x9, [x0, #0]
	ror x9, x9, #11
	movz x10, #31, lsl #0
	movk x10, #31, lsl #16
	movk x10, #31, lsl #32
	movk x10, #31, lsl #48
	and x11, x9, x10
	ldr x9, [x0, #0]
	ror x9, x9, #59
	movz x10, #8160, lsl #0
	movk x10, #8160, lsl #16
	movk x10, #8160, lsl #32
	movk x10, #8160, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #43
	movz x10, #57344, lsl #0
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #43
	movz x10, #0, lsl #0
	movk x10, #57344, lsl #16
	movk x10, #57344, lsl #32
	movk x10, #57344, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #80]
	ldr x9, [x0, #8]
	ror x9, x9, #11
	movz x10, #31, lsl #0
	movk x10, #31, lsl #16
	movk x10, #31, lsl #32
	movk x10, #31, lsl #48
	and x11, x9, x10
	ldr x9, [x0, #8]
	ror x9, x9, #59
	movz x10, #8160, lsl #0
	movk x10, #8160, lsl #16
	movk x10, #8160, lsl #32
	movk x10, #8160, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #43
	movz x10, #57344, lsl #0
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #43
	movz x10, #0, lsl #0
	movk x10, #57344, lsl #16
	movk x10, #57344, lsl #32
	movk x10, #57344, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #88]
	ldr x9, [x0, #0]
	ror x9, x9, #34
	movz x10, #63, lsl #0
	movk x10, #63, lsl #16
	and x11, x9, x10
	ldr x9, [x0, #0]
	ror x9, x9, #18
	movz x10, #16320, lsl #0
	movk x10, #16320, lsl #16
	movk x10, #16320, lsl #32
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #0]
	ror x9, x9, #2
	movz x10, #49152, lsl #0
	movk x10, #49152, lsl #16
	movk x10, #49152, lsl #32
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #34
	movz x10, #0, lsl #0
	movk x10, #63, lsl #32
	movk x10, #63, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #18
	movz x10, #0, lsl #0
	movk x10, #16320, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	ldr x9, [x0, #8]
	ror x9, x9, #2
	movz x10, #0, lsl #0
	movk x10, #49152, lsl #48
	and x9, x9, x10
	eor x11, x11, x9
	str x11, [x1, #96]
	movz x9, #0, lsl #0
	movz x11, #0, lsl #0
	ret
	.p2align 6

vg_idea_invert_key:
	movz x15, #65535, lsl #0
	ldr w5, [x0, #96]
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	add x9, x3, #0
	ldr w4, [x0, #96]
	lsr x4, x4, #16
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w4, [x0, #100]
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w5, [x0, #100]
	lsr x5, x5, #16
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #0]
	ldr w3, [x0, #92]
	and x3, x3, x15
	add x9, x3, #0
	ldr w3, [x0, #92]
	lsr x3, x3, #16
	and x3, x3, x15
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w5, [x0, #84]
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w4, [x0, #88]
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #8]
	ldr w4, [x0, #84]
	lsr x4, x4, #16
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	add x9, x3, #0
	ldr w5, [x0, #88]
	lsr x5, x5, #16
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w3, [x0, #80]
	and x3, x3, x15
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w3, [x0, #80]
	lsr x3, x3, #16
	and x3, x3, x15
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #16]
	ldr w5, [x0, #72]
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	add x9, x3, #0
	ldr w4, [x0, #76]
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w4, [x0, #72]
	lsr x4, x4, #16
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w5, [x0, #76]
	lsr x5, x5, #16
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #24]
	ldr w3, [x0, #68]
	and x3, x3, x15
	add x9, x3, #0
	ldr w3, [x0, #68]
	lsr x3, x3, #16
	and x3, x3, x15
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w5, [x0, #60]
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w4, [x0, #64]
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #32]
	ldr w4, [x0, #60]
	lsr x4, x4, #16
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	add x9, x3, #0
	ldr w5, [x0, #64]
	lsr x5, x5, #16
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w3, [x0, #56]
	and x3, x3, x15
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w3, [x0, #56]
	lsr x3, x3, #16
	and x3, x3, x15
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #40]
	ldr w5, [x0, #48]
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	add x9, x3, #0
	ldr w4, [x0, #52]
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w4, [x0, #48]
	lsr x4, x4, #16
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w5, [x0, #52]
	lsr x5, x5, #16
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #48]
	ldr w3, [x0, #44]
	and x3, x3, x15
	add x9, x3, #0
	ldr w3, [x0, #44]
	lsr x3, x3, #16
	and x3, x3, x15
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w5, [x0, #36]
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w4, [x0, #40]
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #56]
	ldr w4, [x0, #36]
	lsr x4, x4, #16
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	add x9, x3, #0
	ldr w5, [x0, #40]
	lsr x5, x5, #16
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w3, [x0, #32]
	and x3, x3, x15
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w3, [x0, #32]
	lsr x3, x3, #16
	and x3, x3, x15
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #64]
	ldr w5, [x0, #24]
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	add x9, x3, #0
	ldr w4, [x0, #28]
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w4, [x0, #24]
	lsr x4, x4, #16
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w5, [x0, #28]
	lsr x5, x5, #16
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #72]
	ldr w3, [x0, #20]
	and x3, x3, x15
	add x9, x3, #0
	ldr w3, [x0, #20]
	lsr x3, x3, #16
	and x3, x3, x15
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w5, [x0, #12]
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w4, [x0, #16]
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #80]
	ldr w4, [x0, #12]
	lsr x4, x4, #16
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	add x9, x3, #0
	ldr w5, [x0, #16]
	lsr x5, x5, #16
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w3, [x0, #8]
	and x3, x3, x15
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w3, [x0, #8]
	lsr x3, x3, #16
	and x3, x3, x15
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #88]
	ldr w5, [x0, #0]
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	add x9, x3, #0
	ldr w4, [x0, #0]
	lsr x4, x4, #16
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #16
	orr x9, x9, x3
	ldr w4, [x0, #4]
	movz x3, #0, lsl #0
	sub x3, x3, x4
	and x3, x3, x15
	lsl x3, x3, #32
	orr x9, x9, x3
	ldr w5, [x0, #4]
	lsr x5, x5, #16
	add x14, x30, #0
	bl {vg_idea_inverse}
	add x30, x14, #0
	lsl x3, x3, #48
	orr x9, x9, x3
	str x9, [x1, #96]
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x9, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	ret
	.p2align 6

vg_idea_ecb:
	cbz x2, 20f
	movz x15, #65535, lsl #0
21:
	dup v0.2d, x30
	bl {vg_idea_crypt}
	umov x30, v0.d[0]
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 21b
20:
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
	ret
	.p2align 6

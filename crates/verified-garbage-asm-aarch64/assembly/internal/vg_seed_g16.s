// The functions of `src/internal/vg_seed_g16.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_g16:
	ldr x6, [x5, #384]
	ldr x7, [x5, #392]
	ldr x8, [x5, #400]
	ldr x9, [x5, #408]
	ldr x10, [x5, #416]
	ldr x11, [x5, #424]
	ldr x12, [x5, #432]
	ldr x13, [x5, #440]
	movz x17, #21845, lsl #0
	movk x17, #21845, lsl #16
	movk x17, #21845, lsl #32
	movk x17, #21845, lsl #48
	movz x19, #13107, lsl #0
	movk x19, #13107, lsl #16
	movk x19, #13107, lsl #32
	movk x19, #13107, lsl #48
	movz x20, #3855, lsl #0
	movk x20, #3855, lsl #16
	movk x20, #3855, lsl #32
	movk x20, #3855, lsl #48
	eor x21, x10, x6, ror #4
	and x21, x21, x20
	eor x10, x10, x21
	eor x6, x6, x21, ror #60
	eor x21, x11, x7, ror #4
	and x21, x21, x20
	eor x11, x11, x21
	eor x7, x7, x21, ror #60
	eor x21, x12, x8, ror #4
	and x21, x21, x20
	eor x12, x12, x21
	eor x8, x8, x21, ror #60
	eor x21, x13, x9, ror #4
	and x21, x21, x20
	eor x13, x13, x21
	eor x9, x9, x21, ror #60
	eor x21, x8, x6, ror #2
	and x21, x21, x19
	eor x8, x8, x21
	eor x6, x6, x21, ror #62
	eor x21, x9, x7, ror #2
	and x21, x21, x19
	eor x9, x9, x21
	eor x7, x7, x21, ror #62
	eor x21, x12, x10, ror #2
	and x21, x21, x19
	eor x12, x12, x21
	eor x10, x10, x21, ror #62
	eor x21, x13, x11, ror #2
	and x21, x21, x19
	eor x13, x13, x21
	eor x11, x11, x21, ror #62
	eor x21, x7, x6, ror #1
	and x21, x21, x17
	eor x7, x7, x21
	eor x6, x6, x21, ror #63
	eor x21, x9, x8, ror #1
	and x21, x21, x17
	eor x9, x9, x21
	eor x8, x8, x21, ror #63
	eor x21, x11, x10, ror #1
	and x21, x21, x17
	eor x11, x11, x21
	eor x10, x10, x21, ror #63
	eor x21, x13, x12, ror #1
	and x21, x21, x17
	eor x13, x13, x21
	eor x12, x12, x21, ror #63
	add x14, x6, #0
	add x15, x7, #0
	add x16, x8, #0
	add x17, x9, #0
	add x19, x10, #0
	add x20, x11, #0
	add x23, x12, #0
	add x24, x13, #0
	add x6, x14, #0
	eor x6, x6, x15
	eor x6, x6, x17
	add x7, x16, #0
	eor x7, x7, x17
	eor x7, x7, x23
	eor x7, x7, x24
	add x8, x19, #0
	eor x8, x8, x20
	eor x8, x8, x24
	add x9, x15, #0
	eor x9, x9, x16
	eor x9, x9, x17
	eor x9, x9, x20
	add x10, x15, #0
	eor x10, x10, x16
	eor x10, x10, x19
	add x11, x17, #0
	eor x11, x11, x19
	add x12, x16, #0
	eor x12, x12, x17
	eor x12, x12, x19
	eor x12, x12, x20
	add x13, x19, #0
	eor x13, x13, x20
	eor x13, x13, x23
	movz x28, #0, lsl #0
	sub x28, x28, #1
	eor x8, x11, x8
	eor x14, x8, x7
	eor x15, x14, x12
	eor x6, x14, x6
	eor x9, x15, x9
	eor x9, x9, x13
	eor x16, x9, x8
	eor x17, x16, x6
	eor x11, x17, x11
	eor x19, x6, x13
	eor x20, x17, x10
	eor x21, x17, x15
	eor x22, x11, x13
	eor x23, x20, x22
	and x24, x20, x17
	eor x25, x16, x10
	eor x10, x9, x10
	eor x9, x20, x9
	and x26, x22, x15
	and x27, x25, x9
	eor x7, x25, x7
	eor x26, x27, x26
	str x17, [x5, #0]
	and x17, x23, x21
	eor x27, x27, x17
	eor x17, x21, x7
	str x20, [x5, #8]
	eor x20, x25, x11
	str x25, [x5, #16]
	and x25, x19, x7
	str x19, [x5, #24]
	and x19, x20, x17
	eor x25, x27, x25
	eor x27, x27, x19
	and x19, x6, x10
	str x7, [x5, #32]
	and x7, x13, x14
	eor x25, x25, x24
	eor x27, x27, x19
	eor x24, x24, x7
	eor x19, x26, x19
	eor x7, x22, x12
	eor x25, x25, x8
	eor x24, x24, x26
	and x26, x11, x12
	eor x24, x24, x7
	eor x19, x19, x26
	eor x26, x11, x14
	eor x19, x19, x26
	eor x27, x27, x16
	eor x16, x25, x27
	and x26, x24, x25
	eor x7, x27, x26
	eor x26, x19, x26
	and x26, x26, x16
	eor x24, x24, x19
	eor x26, x27, x26
	eor x25, x25, x26
	and x13, x26, x13
	eor x16, x7, x26
	and x27, x27, x16
	eor x25, x27, x25
	and x22, x25, x22
	eor x27, x7, x27
	and x7, x24, x7
	eor x19, x19, x7
	and x15, x25, x15
	and x27, x19, x27
	eor x27, x27, x24
	eor x24, x19, x27
	and x20, x24, x20
	eor x7, x19, x26
	and x10, x7, x10
	and x24, x24, x17
	and x23, x27, x23
	and x6, x7, x6
	eor x6, x6, x20
	and x21, x27, x21
	eor x27, x27, x25
	eor x7, x7, x27
	eor x20, x13, x20
	eor x25, x26, x25
	and x26, x26, x14
	eor x24, x24, x21
	eor x10, x24, x10
	and x9, x7, x9
	eor x24, x24, x9
	eor x24, x24, x26
	eor x15, x15, x26
	and x12, x25, x12
	and x25, x25, x11
	eor x24, x24, x12
	ldr x12, [x5, #16]
	and x7, x7, x12
	ldr x12, [x5, #32]
	and x12, x19, x12
	eor x7, x7, x23
	eor x21, x21, x12
	ldr x12, [x5, #8]
	and x12, x27, x12
	ldr x11, [x5, #24]
	and x19, x19, x11
	eor x12, x7, x12
	eor x21, x21, x15
	eor x20, x20, x12
	eor x12, x12, x19
	eor x12, x12, x28
	ldr x11, [x5, #0]
	and x27, x27, x11
	eor x8, x20, x25
	eor x24, x24, x27
	eor x6, x6, x7
	eor x6, x6, x21
	eor x6, x6, x28
	eor x11, x21, x12
	eor x9, x12, x9
	eor x9, x9, x28
	eor x15, x9, x15
	eor x9, x9, x8
	eor x19, x6, x19
	eor x19, x19, x28
	eor x19, x19, x22
	eor x9, x9, x10
	eor x9, x9, x28
	eor x15, x15, x27
	eor x19, x19, x23
	eor x10, x19, x13
	add x7, x12, #0
	str x9, [x5, #0]
	add x9, x24, #0
	ldr x12, [x5, #0]
	add x13, x15, #0
	add x14, x6, #0
	add x15, x7, #0
	add x16, x8, #0
	add x17, x9, #0
	add x19, x10, #0
	add x20, x11, #0
	add x23, x12, #0
	add x24, x13, #0
	movz x25, #255, lsl #0
	movk x25, #255, lsl #16
	movk x25, #255, lsl #32
	movk x25, #255, lsl #48
	movz x26, #65280, lsl #0
	movk x26, #65280, lsl #16
	movk x26, #65280, lsl #32
	movk x26, #65280, lsl #48
	and x6, x15, x26
	and x21, x16, x25
	eor x6, x6, x21
	and x21, x17, x26
	eor x6, x6, x21
	and x21, x19, x25
	eor x6, x6, x21
	and x21, x20, x25
	eor x6, x6, x21
	and x21, x23, x25
	eor x6, x6, x21
	and x7, x15, x26
	and x21, x16, x25
	eor x7, x7, x21
	eor x7, x7, x19
	and x21, x20, x26
	eor x7, x7, x21
	eor x7, x7, x23
	eor x7, x7, x24
	add x8, x14, #0
	and x21, x15, x25
	eor x8, x8, x21
	and x21, x16, x26
	eor x8, x8, x21
	and x21, x17, x26
	eor x8, x8, x21
	eor x8, x8, x19
	eor x8, x8, x23
	add x9, x14, #0
	and x21, x15, x26
	eor x9, x9, x21
	and x21, x16, x25
	eor x9, x9, x21
	and x21, x17, x26
	eor x9, x9, x21
	eor x9, x9, x19
	eor x9, x9, x20
	eor x9, x9, x23
	and x21, x24, x25
	eor x9, x9, x21
	and x10, x14, x25
	and x21, x16, x25
	eor x10, x10, x21
	eor x10, x10, x17
	and x21, x19, x25
	eor x10, x10, x21
	eor x10, x10, x23
	and x21, x24, x26
	eor x10, x10, x21
	and x11, x14, x25
	and x21, x15, x25
	eor x11, x11, x21
	eor x11, x11, x17
	and x21, x19, x26
	eor x11, x11, x21
	eor x11, x11, x20
	eor x11, x11, x23
	and x12, x14, x25
	and x21, x15, x26
	eor x12, x12, x21
	and x21, x16, x26
	eor x12, x12, x21
	and x21, x17, x26
	eor x12, x12, x21
	and x21, x19, x25
	eor x12, x12, x21
	and x21, x20, x25
	eor x12, x12, x21
	eor x12, x12, x23
	and x13, x15, x25
	eor x13, x13, x17
	and x21, x23, x25
	eor x13, x13, x21
	and x21, x24, x25
	eor x13, x13, x21
	movz x17, #21845, lsl #0
	movk x17, #21845, lsl #16
	movk x17, #21845, lsl #32
	movk x17, #21845, lsl #48
	movz x19, #13107, lsl #0
	movk x19, #13107, lsl #16
	movk x19, #13107, lsl #32
	movk x19, #13107, lsl #48
	movz x20, #3855, lsl #0
	movk x20, #3855, lsl #16
	movk x20, #3855, lsl #32
	movk x20, #3855, lsl #48
	eor x21, x10, x6, ror #4
	and x21, x21, x20
	eor x10, x10, x21
	eor x6, x6, x21, ror #60
	eor x21, x11, x7, ror #4
	and x21, x21, x20
	eor x11, x11, x21
	eor x7, x7, x21, ror #60
	eor x21, x12, x8, ror #4
	and x21, x21, x20
	eor x12, x12, x21
	eor x8, x8, x21, ror #60
	eor x21, x13, x9, ror #4
	and x21, x21, x20
	eor x13, x13, x21
	eor x9, x9, x21, ror #60
	eor x21, x8, x6, ror #2
	and x21, x21, x19
	eor x8, x8, x21
	eor x6, x6, x21, ror #62
	eor x21, x9, x7, ror #2
	and x21, x21, x19
	eor x9, x9, x21
	eor x7, x7, x21, ror #62
	eor x21, x12, x10, ror #2
	and x21, x21, x19
	eor x12, x12, x21
	eor x10, x10, x21, ror #62
	eor x21, x13, x11, ror #2
	and x21, x21, x19
	eor x13, x13, x21
	eor x11, x11, x21, ror #62
	eor x21, x7, x6, ror #1
	and x21, x21, x17
	eor x7, x7, x21
	eor x6, x6, x21, ror #63
	eor x21, x9, x8, ror #1
	and x21, x21, x17
	eor x9, x9, x21
	eor x8, x8, x21, ror #63
	eor x21, x11, x10, ror #1
	and x21, x21, x17
	eor x11, x11, x21
	eor x10, x10, x21, ror #63
	eor x21, x13, x12, ror #1
	and x21, x21, x17
	eor x13, x13, x21
	eor x12, x12, x21, ror #63
	movz x14, #53244, lsl #0
	movk x14, #53244, lsl #16
	movk x14, #53244, lsl #32
	movk x14, #53244, lsl #48
	movz x15, #16371, lsl #0
	movk x15, #243, lsl #16
	movk x15, #16371, lsl #32
	movk x15, #243, lsl #48
	movz x19, #0, lsl #0
	movk x19, #16128, lsl #16
	movk x19, #16128, lsl #48
	movz x16, #64719, lsl #0
	movk x16, #64719, lsl #32
	movz x23, #0, lsl #0
	movk x23, #64719, lsl #16
	movk x23, #64719, lsl #48
	movz x17, #63, lsl #0
	movk x17, #63, lsl #32
	movz x24, #62208, lsl #0
	movk x24, #62271, lsl #16
	movk x24, #62208, lsl #32
	movk x24, #62271, lsl #48
	movz x25, #59179, lsl #0
	movk x25, #59179, lsl #16
	movk x25, #59179, lsl #32
	movk x25, #59179, lsl #48
	and x22, x6, x14
	ror x21, x6, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x6, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x6, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x6, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x6, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x6, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #384]
	and x22, x7, x14
	ror x21, x7, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x7, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x7, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x7, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x7, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x7, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #392]
	and x22, x8, x14
	ror x21, x8, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x8, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x8, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x8, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x8, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x8, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #400]
	and x22, x9, x14
	ror x21, x9, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x9, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x9, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x9, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x9, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x9, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #408]
	and x22, x10, x14
	ror x21, x10, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x10, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x10, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x10, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x10, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x10, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #416]
	and x22, x11, x14
	ror x21, x11, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x11, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x11, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x11, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x11, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x11, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #424]
	and x22, x12, x14
	ror x21, x12, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x12, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x12, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x12, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x12, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x12, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #432]
	and x22, x13, x14
	ror x21, x13, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x13, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x13, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x13, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x13, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x13, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #440]
	ret
	.p2align 6

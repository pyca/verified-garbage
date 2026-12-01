// The functions of `src/internal/vg_camellia_from_bs.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_from_bs:
	movz x14, #0, lsl #0
	movk x14, #65535, lsl #16
	movz x15, #65280, lsl #0
	movk x15, #65280, lsl #32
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
	eor x21, x6, x6, ror #8
	and x21, x21, x15
	eor x6, x6, x21
	eor x6, x6, x21, ror #56
	eor x21, x7, x7, ror #8
	and x21, x21, x15
	eor x7, x7, x21
	eor x7, x7, x21, ror #56
	eor x21, x8, x8, ror #8
	and x21, x21, x15
	eor x8, x8, x21
	eor x8, x8, x21, ror #56
	eor x21, x9, x9, ror #8
	and x21, x21, x15
	eor x9, x9, x21
	eor x9, x9, x21, ror #56
	eor x21, x10, x10, ror #8
	and x21, x21, x15
	eor x10, x10, x21
	eor x10, x10, x21, ror #56
	eor x21, x11, x11, ror #8
	and x21, x21, x15
	eor x11, x11, x21
	eor x11, x11, x21, ror #56
	eor x21, x12, x12, ror #8
	and x21, x21, x15
	eor x12, x12, x21
	eor x12, x12, x21, ror #56
	eor x21, x13, x13, ror #8
	and x21, x21, x15
	eor x13, x13, x21
	eor x13, x13, x21, ror #56
	eor x21, x6, x6, ror #16
	and x21, x21, x14
	eor x6, x6, x21
	eor x6, x6, x21, ror #48
	eor x21, x7, x7, ror #16
	and x21, x21, x14
	eor x7, x7, x21
	eor x7, x7, x21, ror #48
	eor x21, x8, x8, ror #16
	and x21, x21, x14
	eor x8, x8, x21
	eor x8, x8, x21, ror #48
	eor x21, x9, x9, ror #16
	and x21, x21, x14
	eor x9, x9, x21
	eor x9, x9, x21, ror #48
	eor x21, x10, x10, ror #16
	and x21, x21, x14
	eor x10, x10, x21
	eor x10, x10, x21, ror #48
	eor x21, x11, x11, ror #16
	and x21, x21, x14
	eor x11, x11, x21
	eor x11, x11, x21, ror #48
	eor x21, x12, x12, ror #16
	and x21, x21, x14
	eor x12, x12, x21
	eor x12, x12, x21, ror #48
	eor x21, x13, x13, ror #16
	and x21, x21, x14
	eor x13, x13, x21
	eor x13, x13, x21, ror #48
	ret
	.p2align 6

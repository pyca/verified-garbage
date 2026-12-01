// The functions of `src/internal/vg_camellia_prepare_key.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_prepare_key:
	ldr x6, [x0, #0]
	movz x15, #0, lsl #0
	movk x15, #65535, lsl #16
	eor x21, x6, x6, ror #16
	and x21, x21, x15
	eor x6, x6, x21
	eor x6, x6, x21, ror #48
	movz x15, #65280, lsl #0
	movk x15, #65280, lsl #32
	eor x21, x6, x6, ror #8
	and x21, x21, x15
	eor x6, x6, x21
	eor x6, x6, x21, ror #56
	movz x15, #257, lsl #0
	movk x15, #257, lsl #16
	movk x15, #257, lsl #32
	movk x15, #257, lsl #48
	add x13, x6, #0
	and x6, x15, x13, ror #0
	eor x6, x6, x6, ror #63
	eor x6, x6, x6, ror #62
	eor x6, x6, x6, ror #60
	and x7, x15, x13, ror #1
	eor x7, x7, x7, ror #63
	eor x7, x7, x7, ror #62
	eor x7, x7, x7, ror #60
	and x8, x15, x13, ror #2
	eor x8, x8, x8, ror #63
	eor x8, x8, x8, ror #62
	eor x8, x8, x8, ror #60
	and x9, x15, x13, ror #3
	eor x9, x9, x9, ror #63
	eor x9, x9, x9, ror #62
	eor x9, x9, x9, ror #60
	and x10, x15, x13, ror #4
	eor x10, x10, x10, ror #63
	eor x10, x10, x10, ror #62
	eor x10, x10, x10, ror #60
	and x11, x15, x13, ror #5
	eor x11, x11, x11, ror #63
	eor x11, x11, x11, ror #62
	eor x11, x11, x11, ror #60
	and x12, x15, x13, ror #6
	eor x12, x12, x12, ror #63
	eor x12, x12, x12, ror #62
	eor x12, x12, x12, ror #60
	and x13, x15, x13, ror #7
	eor x13, x13, x13, ror #63
	eor x13, x13, x13, ror #62
	eor x13, x13, x13, ror #60
	str x6, [x1, #0]
	str x7, [x1, #8]
	str x8, [x1, #16]
	str x9, [x1, #24]
	str x10, [x1, #32]
	str x11, [x1, #40]
	str x12, [x1, #48]
	str x13, [x1, #56]
	add x1, x1, #64
	ret
	.p2align 6

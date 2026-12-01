// The functions of `src/internal/vg_sm4_prepare_keys.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_prepare_keys:
	add x5, x2, #0
	str x19, [x5, #3072]
	str x20, [x5, #3080]
	str x21, [x5, #3088]
	str x22, [x5, #3096]
	str x23, [x5, #3104]
	str x24, [x5, #3112]
	str x25, [x5, #3120]
	str x26, [x5, #3128]
	str x27, [x5, #3136]
	str x28, [x5, #3144]
	movz x21, #255, lsl #0
	movk x21, #255, lsl #16
	movk x21, #255, lsl #32
	movk x21, #255, lsl #48
	str x21, [x5, #384]
	movz x21, #65280, lsl #0
	movk x21, #65280, lsl #16
	movk x21, #65280, lsl #32
	movk x21, #65280, lsl #48
	str x21, [x5, #392]
	movz x21, #65535, lsl #0
	movk x21, #65535, lsl #32
	str x21, [x5, #400]
	cbz x1, 20f
	add x4, x5, #0
	add x4, x4, #3008
	movz x1, #0, lsl #0
	sub x1, x1, #64
	b 21f
20:
	add x4, x5, #0
	add x4, x4, #1024
	movz x1, #64, lsl #0
21:
	movz x3, #32, lsl #0
22:
	ldr w6, [x0, #0]
	movz x22, #255, lsl #0
	and x21, x22, x6, ror #24
	movz x22, #255, lsl #16
	and x23, x22, x6, ror #0
	eor x21, x21, x23
	movz x22, #255, lsl #32
	and x23, x22, x6, ror #40
	eor x21, x21, x23
	movz x22, #255, lsl #48
	and x23, x22, x6, ror #16
	eor x13, x21, x23
	movz x22, #1, lsl #0
	movk x22, #1, lsl #16
	movk x22, #1, lsl #32
	movk x22, #1, lsl #48
	and x6, x22, x13, ror #0
	eor x6, x6, x6, ror #63
	eor x6, x6, x6, ror #62
	eor x6, x6, x6, ror #60
	eor x6, x6, x6, ror #56
	and x7, x22, x13, ror #1
	eor x7, x7, x7, ror #63
	eor x7, x7, x7, ror #62
	eor x7, x7, x7, ror #60
	eor x7, x7, x7, ror #56
	and x8, x22, x13, ror #2
	eor x8, x8, x8, ror #63
	eor x8, x8, x8, ror #62
	eor x8, x8, x8, ror #60
	eor x8, x8, x8, ror #56
	and x9, x22, x13, ror #3
	eor x9, x9, x9, ror #63
	eor x9, x9, x9, ror #62
	eor x9, x9, x9, ror #60
	eor x9, x9, x9, ror #56
	and x10, x22, x13, ror #4
	eor x10, x10, x10, ror #63
	eor x10, x10, x10, ror #62
	eor x10, x10, x10, ror #60
	eor x10, x10, x10, ror #56
	and x11, x22, x13, ror #5
	eor x11, x11, x11, ror #63
	eor x11, x11, x11, ror #62
	eor x11, x11, x11, ror #60
	eor x11, x11, x11, ror #56
	and x12, x22, x13, ror #6
	eor x12, x12, x12, ror #63
	eor x12, x12, x12, ror #62
	eor x12, x12, x12, ror #60
	eor x12, x12, x12, ror #56
	and x13, x22, x13, ror #7
	eor x13, x13, x13, ror #63
	eor x13, x13, x13, ror #62
	eor x13, x13, x13, ror #60
	eor x13, x13, x13, ror #56
	str x6, [x4, #0]
	str x7, [x4, #8]
	str x8, [x4, #16]
	str x9, [x4, #24]
	str x10, [x4, #32]
	str x11, [x4, #40]
	str x12, [x4, #48]
	str x13, [x4, #56]
	add x4, x4, x1
	add x0, x0, #4
	sub x3, x3, #1
	cbnz x3, 22b
	ldr x19, [x5, #3072]
	ldr x20, [x5, #3080]
	ldr x21, [x5, #3088]
	ldr x22, [x5, #3096]
	ldr x23, [x5, #3104]
	ldr x24, [x5, #3112]
	ldr x25, [x5, #3120]
	ldr x26, [x5, #3128]
	ldr x27, [x5, #3136]
	ldr x28, [x5, #3144]
	ret
	.p2align 6

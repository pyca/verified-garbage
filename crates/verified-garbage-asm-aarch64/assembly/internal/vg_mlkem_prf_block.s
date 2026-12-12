// The functions of `src/internal/vg_mlkem_prf_block.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_prf_block:
	ldr x9, [x1, #0]
	str x9, [x27, #0]
	ldr x9, [x1, #8]
	str x9, [x27, #8]
	ldr x9, [x1, #16]
	str x9, [x27, #16]
	ldr x9, [x1, #24]
	str x9, [x27, #24]
	add x9, x2, #0
	str x9, [x27, #32]
	movz x9, #0, lsl #0
	str x9, [x27, #40]
	movz x9, #0, lsl #0
	str x9, [x27, #48]
	movz x9, #0, lsl #0
	str x9, [x27, #56]
	movz x9, #0, lsl #0
	str x9, [x27, #64]
	movz x9, #0, lsl #0
	str x9, [x27, #72]
	movz x9, #0, lsl #0
	str x9, [x27, #80]
	movz x9, #0, lsl #0
	str x9, [x27, #88]
	movz x9, #0, lsl #0
	str x9, [x27, #96]
	movz x9, #0, lsl #0
	str x9, [x27, #104]
	movz x9, #0, lsl #0
	str x9, [x27, #112]
	movz x9, #0, lsl #0
	str x9, [x27, #120]
	movz x9, #32768, lsl #48
	str x9, [x27, #128]
	movz x9, #0, lsl #0
	str x9, [x27, #136]
	movz x9, #0, lsl #0
	str x9, [x27, #144]
	movz x9, #0, lsl #0
	str x9, [x27, #152]
	movz x9, #0, lsl #0
	str x9, [x27, #160]
	movz x9, #0, lsl #0
	str x9, [x27, #168]
	movz x9, #0, lsl #0
	str x9, [x27, #176]
	movz x9, #0, lsl #0
	str x9, [x27, #184]
	movz x9, #0, lsl #0
	str x9, [x27, #192]
	ret
	.p2align 6

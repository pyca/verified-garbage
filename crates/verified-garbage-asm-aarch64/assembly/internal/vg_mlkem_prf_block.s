// The functions of `src/internal/vg_mlkem_prf_block.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_prf_block:
	ldr x9, [x1, #0]
	str x9, [x28, #0]
	ldr x9, [x1, #8]
	str x9, [x28, #8]
	ldr x9, [x1, #16]
	str x9, [x28, #16]
	ldr x9, [x1, #24]
	str x9, [x28, #24]
	add x9, x2, #0
	str x9, [x28, #32]
	movz x9, #0, lsl #0
	str x9, [x28, #40]
	movz x9, #0, lsl #0
	str x9, [x28, #48]
	movz x9, #0, lsl #0
	str x9, [x28, #56]
	movz x9, #0, lsl #0
	str x9, [x28, #64]
	movz x9, #0, lsl #0
	str x9, [x28, #72]
	movz x9, #0, lsl #0
	str x9, [x28, #80]
	movz x9, #0, lsl #0
	str x9, [x28, #88]
	movz x9, #0, lsl #0
	str x9, [x28, #96]
	movz x9, #0, lsl #0
	str x9, [x28, #104]
	movz x9, #0, lsl #0
	str x9, [x28, #112]
	movz x9, #0, lsl #0
	str x9, [x28, #120]
	movz x9, #32768, lsl #48
	str x9, [x28, #128]
	movz x9, #0, lsl #0
	str x9, [x28, #136]
	movz x9, #0, lsl #0
	str x9, [x28, #144]
	movz x9, #0, lsl #0
	str x9, [x28, #152]
	movz x9, #0, lsl #0
	str x9, [x28, #160]
	movz x9, #0, lsl #0
	str x9, [x28, #168]
	movz x9, #0, lsl #0
	str x9, [x28, #176]
	movz x9, #0, lsl #0
	str x9, [x28, #184]
	movz x9, #0, lsl #0
	str x9, [x28, #192]
	ret
	.p2align 6

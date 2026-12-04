// The functions of `src/internal/vg_mldsa_windows.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_windows:
	movz x2, #256, lsl #0
	movz x3, #65535, lsl #0
	movk x3, #65535, lsl #16
	movz x4, #256, lsl #0
	movz x5, #4, lsl #0
20:
	ldr w6, [x0, #0]
	add x0, x0, #4
	lsr x7, x6, #14
	and x7, x7, x4
	add x7, x7, x2
	str w7, [x1, #0]
	add x6, x6, x3
	lsr x6, x6, #30
	and x6, x6, x5
	add x1, x1, x6
	sub x2, x2, #1
	cbnz x2, 20b
	ret
	.p2align 6

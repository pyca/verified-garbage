// The functions of `src/internal/vg_p384_window_load.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_window_load:
	ldr x4, [x1, #0]
	str x4, [x0, #928]
	ldr x4, [x1, #8]
	str x4, [x0, #936]
	ldr x4, [x1, #16]
	str x4, [x0, #944]
	ldr x4, [x1, #24]
	str x4, [x0, #952]
	ldr x4, [x1, #32]
	str x4, [x0, #960]
	ldr x4, [x1, #40]
	str x4, [x0, #968]
	ret
	.p2align 6

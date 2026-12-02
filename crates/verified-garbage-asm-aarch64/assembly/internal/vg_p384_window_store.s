// The functions of `src/internal/vg_p384_window_store.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_window_store:
	ldr x4, [x0, #928]
	str x4, [x1, #0]
	ldr x4, [x0, #936]
	str x4, [x1, #8]
	ldr x4, [x0, #944]
	str x4, [x1, #16]
	ldr x4, [x0, #952]
	str x4, [x1, #24]
	ldr x4, [x0, #960]
	str x4, [x1, #32]
	ldr x4, [x0, #968]
	str x4, [x1, #40]
	ret
	.p2align 6

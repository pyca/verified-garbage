// The functions of `src/internal/vg_p521_window_store.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_window_store:
	ldr x4, [x0, #1360]
	str x4, [x1, #0]
	ldr x4, [x0, #1368]
	str x4, [x1, #8]
	ldr x4, [x0, #1376]
	str x4, [x1, #16]
	ldr x4, [x0, #1384]
	str x4, [x1, #24]
	ldr x4, [x0, #1392]
	str x4, [x1, #32]
	ldr x4, [x0, #1400]
	str x4, [x1, #40]
	ldr x4, [x0, #1408]
	str x4, [x1, #48]
	ldr x4, [x0, #1416]
	str x4, [x1, #56]
	ldr x4, [x0, #1424]
	str x4, [x1, #64]
	ret
	.p2align 6

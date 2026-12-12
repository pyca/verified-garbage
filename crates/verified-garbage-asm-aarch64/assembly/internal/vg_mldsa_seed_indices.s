// The functions of `src/internal/vg_mldsa_seed_indices.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_seed_indices:
	strb w9, [x26, #1440]
	lsr x9, x9, #8
	strb w9, [x26, #1441]
	lsr x9, x9, #8
	strb w9, [x26, #1474]
	lsr x9, x9, #8
	strb w9, [x26, #1475]
	lsr x9, x9, #8
	strb w9, [x26, #1508]
	lsr x9, x9, #8
	strb w9, [x26, #1509]
	lsr x9, x9, #8
	ret
	.p2align 6
